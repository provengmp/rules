import GmpRules.Core

/-!
# 21 CFR 211.25, 211.28 and 211.34: personnel and consultants

Most of Subpart B is judgment ("education, training, and experience ... to enable that person
to perform the assigned functions"; "clean clothing appropriate for the duties"). Judgments have
no proof; the YAML names who decides and on what evidence. The parts that are hard rules are
proved here:

* 211.25(a): people do only the operations they are trained in; CGMP training is kept current
  (a metric whose interval the firm sets).
* 211.28(c): only people authorized by supervisors enter limited-access areas.
* 211.28(d): a person with an illness or open lesion that may affect the product is kept away
  from direct contact until the condition is corrected or medically cleared; everyone is
  instructed to report such conditions.
* 211.34: a consultant is engaged only with a record of name, address, qualifications and the
  type of service.
-/

namespace GmpRules.Part211.Personnel
open GmpRules

/-! ## 211.25(a): trained in the operations they perform -/

/-- A worker's training has two parts, and 211.25(a) asks for both: training in the operation itself,
and training in CGMP (the regulations and the written procedures) as they relate to that operation. -/
structure Worker where
  trainedIn : List Nat     -- operations the worker is trained to perform
  cgmpFor   : List Nat     -- operations for which the worker is trained in the CGMP that applies
  assigned  : List Nat     -- operations the worker is assigned to perform
  deriving Repr

inductive AssignEvent where
  | assign (op : Nat)
  | train (op : Nat)       -- training in the operation
  | trainCgmp (op : Nat)   -- training in the CGMP regulations and procedures for that operation
  deriving Repr

/-- Fully trained for an operation: in the operation AND in its CGMP. -/
def FullyTrained (op : Nat) (w : Worker) : Prop := op ∈ w.trainedIn ∧ op ∈ w.cgmpFor

instance (op : Nat) (w : Worker) : Decidable (FullyTrained op w) := by
  unfold FullyTrained; infer_instance

def assignStep (w : Worker) : AssignEvent → Worker
  | .train op     => { w with trainedIn := op :: w.trainedIn }
  | .trainCgmp op => { w with cgmpFor := op :: w.cgmpFor }
  | .assign op    => if FullyTrained op w then { w with assigned := op :: w.assigned } else w

/-- Some assigned operation the worker is not fully trained for. -/
def UntrainedAssignment (w : Worker) : Prop := ∃ op ∈ w.assigned, ¬ FullyTrained op w

/-- 211.25(a) must not: nobody is ever assigned an operation unless they are trained both in the
operation and in the CGMP that applies to it. -/
theorem r211_25_a_mustNot : NeverBecomes assignStep UntrainedAssignment := by
  intro w e good bad
  obtain ⟨op, hin, hnot⟩ := bad
  apply good
  unfold UntrainedAssignment
  unfold FullyTrained at hnot ⊢
  cases e with
  | train t =>
      simp only [assignStep, List.mem_cons] at hin hnot
      exact ⟨op, hin, fun ⟨a, b⟩ => hnot ⟨Or.inr a, b⟩⟩
  | trainCgmp t =>
      simp only [assignStep, List.mem_cons] at hin hnot
      exact ⟨op, hin, fun ⟨a, b⟩ => hnot ⟨a, Or.inr b⟩⟩
  | assign a =>
      by_cases h : FullyTrained a w
      · simp only [assignStep, h, ↓reduceIte, List.mem_cons] at hin hnot
        rcases hin with rfl | hin
        · exact absurd h hnot
        · exact ⟨op, hin, hnot⟩
      · simp only [assignStep, h, ↓reduceIte] at hin hnot
        exact ⟨op, hin, hnot⟩

def AssignedTo (op : Nat) (w : Worker) : Prop := op ∈ w.assigned
def TrainedFor (op : Nat) (w : Worker) : Prop := FullyTrained op w

/-- 211.25(a) must: a worker trained in the operation and its CGMP can be assigned it. -/
theorem r211_25_a_must (op : Nat) : DoesWhenAllowed assignStep (.assign op) (AssignedTo op) (TrainedFor op) := by
  intro w h _
  have h' : FullyTrained op w := h
  simp [assignStep, h', AssignedTo]

theorem r211_25_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := AssignEvent)) (.assign 7) (AssignedTo 7) (TrainedFor 7) :=
  doNothing_fails_must _ _ _ { trainedIn := [7], cgmpFor := [7], assigned := [] }
    (by simp [TrainedFor, FullyTrained]) (by simp [AssignedTo])

/-- Training in the operation alone is not enough: without the CGMP training, the assignment is
refused. -/
theorem operation_training_alone_fails :
    (assignStep { trainedIn := [7], cgmpFor := [], assigned := [] } (.assign 7)).assigned = [] := by
  simp [assignStep, FullyTrained]

/-- 211.25(a) "on a continuing basis and with sufficient frequency": a **metric**. The rule does
not give the interval; the firm sets `maxDays` in its training procedure. Training is current
when the days since the last CGMP training are at most that interval. -/
def TrainingCurrent (lastTrainingDay today maxDays : Nat) : Prop := today - lastTrainingDay ≤ maxDays

instance (a b c : Nat) : Decidable (TrainingCurrent a b c) := by unfold TrainingCurrent; infer_instance

example : TrainingCurrent 100 400 365 := by decide       -- 300 days since training, annual interval
example : ¬ TrainingCurrent 100 500 365 := by decide     -- 400 days: overdue

/-! ## 211.28(c): limited-access areas -/

structure Entry where
  authorized : Bool
  inArea     : Bool
  deriving Repr

inductive AccessEvent where
  | authorize (who : Role)
  | enter
  | leave
  deriving Repr

def accessStep (p : Entry) : AccessEvent → Entry
  | .authorize who => if who = .supervisor then { p with authorized := true } else p
  | .enter         => if p.authorized then { p with inArea := true } else p
  | .leave         => { p with inArea := false }

def InArea (p : Entry) : Prop := p.inArea = true
def Authorized (p : Entry) : Prop := p.authorized = true

/-- 211.28(c) must not: nobody enters a limited-access area without a supervisor's authorization. -/
theorem r211_28_c_mustNot : NeverWithout accessStep InArea Authorized := by
  intro p e notIn nowIn
  unfold InArea at notIn nowIn
  cases e with
  | authorize who => simp only [accessStep] at nowIn; split at nowIn <;> simp_all
  | enter =>
      simp only [accessStep] at nowIn
      split at nowIn
      · next h => exact h
      · simp_all
  | leave => simp [accessStep] at nowIn

/-- 211.28(c) must: an authorized person can enter. -/
theorem r211_28_c_must : DoesWhenAllowed accessStep .enter InArea Authorized := by
  intro p h _
  simp [accessStep, show p.authorized = true from h, InArea]

theorem r211_28_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := AccessEvent)) .enter InArea Authorized :=
  doNothing_fails_must _ _ _ { authorized := true, inArea := false } (by simp [Authorized]) (by simp [InArea])

/-- Only a supervisor's authorization counts. -/
theorem r211_28_c_only_supervisor (p : Entry) : accessStep p (.authorize .production) = p := by
  simp [accessStep]

/-! ## 211.28(d): illness and open lesions -/

structure HealthState where
  instructedToReport : Bool    -- told to report health conditions
  condition          : Bool    -- an apparent illness or open lesion that may affect the product
  cleared            : Bool    -- determined by competent medical personnel not to jeopardize product
  working            : Bool    -- assigned any work at all in the firm (warehouse, laboratory, ...)
  directContact      : Bool    -- assigned to direct contact with materials or product
  deriving Repr

inductive HealthEvent where
  | instruct
  | conditionShown            -- by medical examination or supervisory observation
  | corrected                 -- the condition is corrected (it no longer exists)
  | clear (who : Role)        -- medical clearance; only competent medical personnel count
  | assignWork                -- any assignment, with or without product contact
  | assignContact
  deriving Repr

/-- The regulation's two ways back to direct contact are both here: the condition is corrected, or
competent medical personnel clear it. Every assignment, of any kind, waits for the instruction to
report health conditions. -/
def healthStep (h : HealthState) : HealthEvent → HealthState
  | .instruct       => { h with instructedToReport := true }
  | .conditionShown => { h with condition := true, cleared := false, directContact := false }
  | .corrected      => { h with condition := false }
  | .clear who      => if who = .medical then { h with cleared := true } else h
  | .assignWork     => if h.instructedToReport = true then { h with working := true } else h
  | .assignContact  =>
      if h.instructedToReport = true ∧ (h.condition = false ∨ h.cleared = true)
      then { h with directContact := true } else h

/-- A person with an uncleared condition is in direct contact with product. -/
def ExposedProduct (h : HealthState) : Prop :=
  h.condition = true ∧ h.cleared = false ∧ h.directContact = true

/-- 211.28(d) must not: nobody with an uncleared condition is ever in direct contact. Showing the
condition removes the person from contact at once. -/
theorem r211_28_d_mustNot : NeverBecomes healthStep ExposedProduct := by
  intro h e good bad
  unfold ExposedProduct at good bad
  cases e <;> simp only [healthStep] at bad <;> (try split at bad) <;> simp_all

def InContact (h : HealthState) : Prop := h.directContact = true
def FitAndInstructed (h : HealthState) : Prop :=
  h.instructedToReport = true ∧ (h.condition = false ∨ h.cleared = true)

/-- 211.28(d) must: a person who is instructed and fit (or cleared) can be assigned. -/
theorem r211_28_d_must : DoesWhenAllowed healthStep .assignContact InContact FitAndInstructed := by
  intro h hf _
  have : h.instructedToReport = true ∧ (h.condition = false ∨ h.cleared = true) := hf
  simp [healthStep, this, InContact]

theorem r211_28_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := HealthEvent)) .assignContact InContact FitAndInstructed :=
  doNothing_fails_must _ _ _
    { instructedToReport := true, condition := false, cleared := false, working := false,
      directContact := false }
    (by simp [FitAndInstructed]) (by simp [InContact])

/-- On the job: assigned any work, with or without direct contact. -/
def OnTheJob (h : HealthState) : Prop := h.working = true ∨ h.directContact = true

/-- 211.28(d) must not: "All personnel shall be instructed". Nobody is assigned ANY work (warehouse,
laboratory, maintenance, or direct contact) before being instructed to report health conditions. -/
theorem r211_28_d_instruct_mustNot :
    NeverWithout healthStep OnTheJob (fun h => h.instructedToReport = true) := by
  intro h e notC nowC
  unfold OnTheJob at notC nowC
  cases e <;> simp only [healthStep] at nowC <;> (try split at nowC) <;> simp_all

/-- A corrected condition is a way back to direct contact, as the regulation says. -/
theorem corrected_condition_allows_contact (h : HealthState) (hi : h.instructedToReport = true) :
    (run healthStep h [.corrected, .assignContact]).directContact = true := by
  simp [run, healthStep, hi]

def Instructed (h : HealthState) : Prop := h.instructedToReport = true

/-- 211.28(d) must: instruction to report is given and recorded. -/
theorem r211_28_d_instruct_must : DoesWhenAllowed healthStep .instruct Instructed (fun _ => True) := by
  intro h _ _
  simp [healthStep, Instructed]

theorem r211_28_d_instruct_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := HealthEvent)) .instruct Instructed (fun _ => True) :=
  doNothing_fails_must _ _ _
    { instructedToReport := false, condition := false, cleared := false, working := false,
      directContact := false }
    trivial (by simp [Instructed])

/-- Clearance by someone who is not competent medical personnel does not count. -/
theorem r211_28_d_only_medical_clears (h : HealthState) : healthStep h (.clear .supervisor) = h := by
  simp [healthStep]

/-! ## 211.34: consultants -/

structure ConsultantRecord where
  name           : Option String
  address        : Option String
  qualifications : Option String
  serviceType    : Option String
  deriving Repr

def ConsultantRecord.complete (r : ConsultantRecord) : Bool :=
  r.name.isSome && r.address.isSome && r.qualifications.isSome && r.serviceType.isSome

structure Engagement where
  record  : ConsultantRecord
  engaged : Bool
  deriving Repr

inductive ConsultEvent where
  | engage
  deriving Repr

def consultStep (g : Engagement) : ConsultEvent → Engagement
  | .engage => if g.record.complete then { g with engaged := true } else g

def Engaged (g : Engagement) : Prop := g.engaged = true
def RecordComplete (g : Engagement) : Prop := g.record.complete = true

/-- 211.34 must not: no consultant is engaged without a record of name, address,
qualifications and type of service. -/
theorem r211_34_record_mustNot : NeverWithout consultStep Engaged RecordComplete := by
  intro g e notE nowE
  unfold Engaged at notE nowE
  cases e
  simp only [consultStep] at nowE
  split at nowE
  · next h => exact h
  · simp_all

/-- 211.34 must: a consultant with a complete record can be engaged. -/
theorem r211_34_record_must : DoesWhenAllowed consultStep .engage Engaged RecordComplete := by
  intro g h _
  simp [consultStep, show g.record.complete = true from h, Engaged]

theorem r211_34_record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ConsultEvent)) .engage Engaged RecordComplete :=
  doNothing_fails_must _ _ _
    { record := { name := some "A. Consultant", address := some "Salt Lake City, UT",
                  qualifications := some "PhD, analytical chemistry", serviceType := some "method validation" },
      engaged := false }
    (by simp [RecordComplete, ConsultantRecord.complete]) (by simp [Engaged])

end GmpRules.Part211.Personnel
