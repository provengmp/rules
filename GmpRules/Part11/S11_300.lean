import GmpRules.Core

/-!
# 21 CFR 11.300: controls for identification codes and passwords

These controls apply to anyone who signs electronically with an identification code combined
with a password. The module models:

* **issuing** an identification code: the register of every code ever issued is checked, and a
  code that was ever issued to another person is refused (so no two people can ever share a
  code-and-password combination);
* **credential age**: a code-and-password issuance older than the firm's check interval cannot
  sign until it is checked, recalled or revised (the interval is the firm's choice, a parameter);
* **lost or compromised devices** (tokens, cards): reporting one deauthorizes it at once, and it
  can never be authorized again;
* **unauthorized attempts**: an attempt is refused, adds no signature, and is reported to the
  system security unit in the same step (no delay); and
* **device testing**: a token or card signs only after its initial test, while its latest test
  showed it functions properly, within the firm's periodic test interval, and with no sign of
  tampering.
-/

namespace GmpRules.Part11.S11_300

open GmpRules

/-! ## 11.300(a): every code-and-password combination is unique -/

/-- A request to issue identification code `idCode` to `person`, checked against `register`:
every (code, person) pair ever issued, never pruned. -/
structure Issuance where
  register : List (Nat × Nat)
  idCode   : Nat
  person   : Nat
  deriving Repr

/-- The code was ever issued to someone else. -/
def Issuance.heldByAnother (i : Issuance) : Bool :=
  i.register.any (fun e => e.1 == i.idCode && e.2 != i.person)

/-- An identification code is issued only if it was never issued to anyone else. -/
def Issuance.ok (i : Issuance) : Bool := !i.heldByAnother

def issueStep : Gated Issuance → Unit → Gated Issuance := gatedStep Issuance.ok

/-- Must not: no identification code is ever issued to a person when it was ever issued to
someone else, so no two people ever share a code-and-password combination. -/
theorem r11_300_a_mustNot :
    NeverWithout issueStep Gated.Done (Gated.Complete Issuance.ok) :=
  gated_mustNot Issuance.ok

/-- Must: a code never issued to anyone else can be issued. -/
theorem r11_300_a_must :
    DoesWhenAllowed issueStep () Gated.Done (Gated.Complete Issuance.ok) :=
  gated_must Issuance.ok

/-- A system that never issues any identification code fails the must. -/
theorem r11_300_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := Issuance))
      (Gated.Complete Issuance.ok) :=
  gated_doNothingFails Issuance.ok ⟨[], 7, 1⟩ (by decide)

/-- Worked example: code 7 once belonged to person 1, who has left; it is never reissued to
person 2. -/
example : Issuance.ok ⟨[(7, 1)], 7, 2⟩ = false := by decide
/-- Worked example: a fresh code is issued. -/
example : Issuance.ok ⟨[(7, 1)], 8, 2⟩ = true := by decide

/-! ## 11.300(b): issuances are periodically checked, recalled or revised -/

/-- The metric: an issuance is current when it was checked, recalled or revised no more than
`interval` days ago. The interval is the firm's choice; the rule below holds for any value. -/
def IssuanceCurrent (interval daysSinceCheck : Nat) : Prop := daysSinceCheck ≤ interval

instance (interval d : Nat) : Decidable (IssuanceCurrent interval d) :=
  inferInstanceAs (Decidable (d ≤ interval))

/-- A signing with a code-and-password, gated on the issuance being current. -/
structure AgedSigning where
  interval       : Nat
  daysSinceCheck : Nat
  deriving Repr

def AgedSigning.ok (a : AgedSigning) : Bool := decide (IssuanceCurrent a.interval a.daysSinceCheck)

def agedStep : Gated AgedSigning → Unit → Gated AgedSigning := gatedStep AgedSigning.ok

/-- For ANY interval the firm picks: an overdue issuance never signs. -/
theorem r11_300_b_mustNot :
    NeverWithout agedStep Gated.Done (Gated.Complete AgedSigning.ok) :=
  gated_mustNot AgedSigning.ok

/-- For any interval: a current issuance signs. -/
theorem r11_300_b_must :
    DoesWhenAllowed agedStep () Gated.Done (Gated.Complete AgedSigning.ok) :=
  gated_must AgedSigning.ok

theorem r11_300_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := AgedSigning))
      (Gated.Complete AgedSigning.ok) :=
  gated_doNothingFails AgedSigning.ok ⟨90, 0⟩ (by decide)

/-- Worked example: with a 90-day interval, a password last revised 91 days ago cannot sign. -/
example : AgedSigning.ok ⟨90, 91⟩ = false := by decide

/-! ## 11.300(c): lost, stolen, missing or compromised devices -/

/-- A token, card or other device that bears or generates code or password information. -/
structure Device where
  compromised : Bool
  authorized  : Bool
  deriving Repr, DecidableEq

inductive DeviceEvent where
  /-- The device is reported lost, stolen, missing or otherwise potentially compromised. -/
  | report
  /-- Someone asks for the device to be authorized for signing. -/
  | authorize
  deriving Repr

/-- Loss management: a report deauthorizes the device at once and marks it compromised; a
compromised device is never authorized again (a replacement is a new device). -/
def deviceStep (d : Device) : DeviceEvent → Device
  | .report    => { compromised := true, authorized := false }
  | .authorize => if d.compromised then d else { d with authorized := true }

/-- The bad state: a compromised device is authorized. -/
def CompromisedButAuthorized (d : Device) : Prop :=
  d.compromised = true ∧ d.authorized = true

/-- Must not: a reported device is never authorized again, whatever happens. -/
theorem r11_300_c_mustNot : NeverBecomes deviceStep CompromisedButAuthorized := by
  intro d e h
  obtain ⟨c, a⟩ := d
  cases e <;> cases c <;> cases a <;>
    simp_all [deviceStep, CompromisedButAuthorized]

/-- Must: reporting a device deauthorizes it at once. -/
theorem r11_300_c_must :
    DoesWhenAllowed deviceStep DeviceEvent.report
      (fun d : Device => d.authorized = false ∧ d.compromised = true) (fun _ => True) := by
  intro d _ _
  simp [deviceStep]

/-- A system that ignores reports fails the must: a lost card stays live. -/
theorem r11_300_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Device) (E := DeviceEvent)) DeviceEvent.report
      (fun d : Device => d.authorized = false ∧ d.compromised = true) (fun _ => True) :=
  doNothing_fails_must DeviceEvent.report
    (fun d : Device => d.authorized = false ∧ d.compromised = true) (fun _ => True)
    ⟨false, true⟩ trivial (by simp)

/-- A replacement (temporary or permanent) is issued only after the firm's controls. -/
structure Replacement where
  identityVerified   : Bool
  oldDeviceDisabled  : Bool
  approvedByAuthority : Bool
  issueRecorded      : Bool
  deriving Repr

def Replacement.ok (r : Replacement) : Bool :=
  r.identityVerified && r.oldDeviceDisabled && r.approvedByAuthority && r.issueRecorded

def replaceStep : Gated Replacement → Unit → Gated Replacement := gatedStep Replacement.ok

theorem r11_300_c2_mustNot :
    NeverWithout replaceStep Gated.Done (Gated.Complete Replacement.ok) :=
  gated_mustNot Replacement.ok

theorem r11_300_c2_must :
    DoesWhenAllowed replaceStep () Gated.Done (Gated.Complete Replacement.ok) :=
  gated_must Replacement.ok

theorem r11_300_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := Replacement))
      (Gated.Complete Replacement.ok) :=
  gated_doNothingFails Replacement.ok ⟨true, true, true, true⟩ (by decide)

/-! ## 11.300(d): transaction safeguards -/

/-- Counts kept by the signing system's safeguards. -/
structure Guard where
  signed       : Nat
  unauthorized : Nat
  reported     : Nat
  deriving Repr

inductive Try where
  | genuine
  | unauthorized
  deriving Repr

/-- An unauthorized attempt adds no signature and is reported to the system security unit in
the same step: there is no delay in which it sits unreported. -/
def guardStep (g : Guard) : Try → Guard
  | .genuine      => { g with signed := g.signed + 1 }
  | .unauthorized => { g with unauthorized := g.unauthorized + 1, reported := g.reported + 1 }

/-- The bad state: some unauthorized attempt has not been reported. -/
def Unreported (g : Guard) : Prop := g.reported < g.unauthorized

/-- Must not: no unauthorized attempt ever goes unreported. -/
theorem r11_300_d_mustNot : NeverBecomes guardStep Unreported := by
  intro g e h
  cases e <;> simp only [guardStep, Unreported] at * <;> omega

/-- Must not: an unauthorized attempt never produces a signature. -/
theorem r11_300_d_noSignature (g : Guard) :
    (guardStep g Try.unauthorized).signed = g.signed := rfl

/-- Must: an unauthorized attempt is reported at once. -/
theorem r11_300_d_must (g : Guard) :
    (guardStep g Try.unauthorized).reported = g.reported + 1 := rfl

/-- A system that does nothing reports nothing, so it fails the must. -/
theorem r11_300_d_doNothingFails :
    ¬ ∀ g : Guard, (doNothing g Try.unauthorized).reported = g.reported + 1 := by
  intro h
  have := h ⟨0, 0, 0⟩
  simp [doNothing] at this

/-! ## 11.300(e): initial and periodic testing of devices -/

/-- A device's test status. `interval` is the firm's periodic test interval, a parameter. -/
structure DeviceTest where
  initialTestPassed : Bool
  /-- The latest test (initial or periodic) showed the device functions properly. -/
  lastTestPassed    : Bool
  daysSinceTest     : Nat
  interval          : Nat
  /-- The latest test found no sign of unauthorized alteration. -/
  unaltered         : Bool
  deriving Repr

def DeviceTest.ok (t : DeviceTest) : Bool :=
  t.initialTestPassed && t.lastTestPassed && decide (t.daysSinceTest ≤ t.interval) && t.unaltered

def deviceUseStep : Gated DeviceTest → Unit → Gated DeviceTest := gatedStep DeviceTest.ok

/-- Must not, for ANY interval: a device is never used to sign before its initial test, past
its periodic test, after its latest test showed it does not function properly, or after a test
found it altered. -/
theorem r11_300_e_mustNot :
    NeverWithout deviceUseStep Gated.Done (Gated.Complete DeviceTest.ok) :=
  gated_mustNot DeviceTest.ok

theorem r11_300_e_must :
    DoesWhenAllowed deviceUseStep () Gated.Done (Gated.Complete DeviceTest.ok) :=
  gated_must DeviceTest.ok

theorem r11_300_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := DeviceTest))
      (Gated.Complete DeviceTest.ok) :=
  gated_doNothingFails DeviceTest.ok ⟨true, true, 0, 180, true⟩ (by decide)

/-- The periodic-test metric: days since the device's last test, at most the firm's interval. -/
def DeviceTestCurrent (interval daysSinceTest : Nat) : Prop := daysSinceTest ≤ interval

/-- Worked example: a card never tested on receipt cannot sign. -/
example : DeviceTest.ok ⟨false, true, 0, 180, true⟩ = false := by decide

/-- Worked example: a token that passed its initial test but failed yesterday's periodic function
test cannot sign, though it is within its interval and shows no tampering. -/
example : DeviceTest.ok ⟨true, false, 1, 180, true⟩ = false := by decide

end GmpRules.Part11.S11_300
