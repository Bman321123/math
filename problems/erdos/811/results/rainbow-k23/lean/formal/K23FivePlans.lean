import K23FiveData

namespace K23.Five
open Triangle Wedge

def letters : List Nat := sides.map Fin.val
def goodWord (m : Nat) (w : Labels) :=
  (edges m).all fun (i,j) => (vertices m).all fun k =>
    if j < k then goodShape (label m w i j) (label m w i k) (label m w j k) else true

def fourWords : List Labels :=
  letters.flatMap fun a => letters.flatMap fun c => letters.filterMap fun e =>
    let v := [7,25,a,35,c,e]
    if goodWord 4 v then some v else none

def fiveWords : List Labels :=
  fourWords.flatMap fun v =>
  letters.flatMap fun b => letters.flatMap fun d => letters.flatMap fun f =>
  letters.filterMap fun g =>
    let w := [7,25,v[2]!,b,35,v[4]!,d,v[5]!,f,g]
    if goodWord 5 w then some w else none

def plans := Six.parse (include_str "../certificates/k23_five_plans.txt")
def planWord (r : Six.Row) : Labels := (r.extract 0 10).toList.map Int.toNat
def planCert (r : Six.Row) := rows[r[10]!.toNat]?
def planPole (r : Six.Row) (i : Nat) : Fin 5 := ⟨r[11+i]!.toNat % 5,by omega⟩
def planPal (r : Six.Row) (c : Colour) : Colour := ⟨r[16+c.val]!.toNat % 6,by omega⟩

private instance (p : Colour → Colour) : Decidable (inj p) := by unfold inj; infer_instance
private instance (p : Colour → Colour) : Decidable (onto p) := by unfold onto; infer_instance

def validPlan (target : Labels) (plan : Six.Row) :=
  decide (plan.size = 22 ∧ target = planWord plan) &&
    match planCert plan with
    | none => false
    | some r =>
      (let m := order r
       let q := fun i : Fin m => planPole plan i.val
       decide (∀ i j, q i = q j → i = j) &&
       decide (inj (planPal plan) ∧ onto (planPal plan)) &&
       (edges m).all (fun (i,j) =>
         sends (planPal plan) (label 5 target (planPole plan i).val (planPole plan j).val)
            (label m (rowShape m r) i j)))

def verifyPlans : List Labels → List Six.Row → Bool
  | [], [] => true
  | w::ws,p::ps => validPlan w p && verifyPlans ws ps
  | _,_ => false

theorem plan_table : verifyPlans fiveWords plans = true := by native_decide

theorem plan_exists {ws : List Labels} {ps : List Six.Row} (h : verifyPlans ws ps = true)
    {w : Labels} (hw : w ∈ ws) : ∃ p, validPlan w p = true := by
  induction ws generalizing ps with
  | nil => simp at hw
  | cons a tail ih =>
    cases ps with
    | nil => simp [verifyPlans] at h
    | cons b rest =>
      simp only [verifyPlans,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | he
      · exact ⟨b,h.1⟩
      · exact ih h.2 he

end K23.Five
