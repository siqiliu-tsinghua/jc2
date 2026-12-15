module

public import J2.TwoTwentyEight.Finite
public import J2.Check.Series

/-! # Coordinates for the two differential operators over the residue field -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight.Candidate
open Polynomial Check

variable {K : Type*} [Field K] {moving : Bool} (c : Candidate K moving)

/-- Keep the old labels for the horizontal case. The moving first row
uses eight consecutive labels after the angular and projective coordinates. -/
def dBase (moving : Bool) : ℕ := if moving then 40 else 17
def coordinate (i : ℕ) : K :=
  if i = 0 then c.D.eval 0 else if i = 1 then c.D.eval 1 else
  if i = 2 then c.E.eval 0 else if i = 3 then c.E.eval 1 else
  if i = 4 then c.u else if i = 5 then c.v else
  if i ≤ 16 then c.U.coeff (i-6) else if i ≤ 23 then c.D.coeff (i-17) else
  if i ≤ 36 then c.V.coeff (i-24) else if i = 37 then c.r else
  if i < 40 then c.d else c.D.coeff (i-40)

def assign (m : ℕ) := c.coordinate (decode m)

theorem val {i : ℕ} (hi : i < 512) : value c.assign (label i) = c.coordinate i :=
  value_label c.coordinate hi

theorem slot {i : ℕ} (hi : i < 512) : Check.eval c.assign (atom i) = c.coordinate i :=
  eval_atom c.coordinate hi

theorem uSeries : ModelsCoeffs c.assign (.slots 6 10) c.U := by
  apply ModelsCoeffs.slots c.data.ud
  intro i hi
  rw [c.val (by omega),coordinate]
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem dSeries : ModelsCoeffs c.assign (.slots (dBase moving) (firstLimit moving)) c.D := by
  apply ModelsCoeffs.slots c.data.dd
  intro i hi
  have h : dBase moving+i < 512 := by
    cases moving <;> simp [firstLimit,dBase] at hi ⊢ <;> omega
  rw [c.val h,coordinate]
  cases moving <;> simp [firstLimit,dBase] at hi ⊢ <;>
    split_ifs <;> first | rfl | omega

theorem vSeries : ModelsCoeffs c.assign (.slots 24 12) c.V := by
  apply ModelsCoeffs.slots c.data.vd
  intro i hi
  rw [c.val (by omega),coordinate]
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

def axisPoly := Series.prod .var (.diff .var (.const 1))
def modelPoly := Series.plus (.plus (.prod .var .var) (.scalar 554 .var)) (.const 1220)

def operator (a b d : ℕ) (s : Series) :=
  let A := axisPoly
  let M := modelPoly
  Series.diff (.diff (.prod (.prod (.scalar a A) M) (.deriv s))
    (.prod (.prod (.scalar b (.deriv A)) M) s)) (.prod (.prod (.scalar d A) (.deriv M)) s)

variable {σ : ℕ → K} {s : Series} {f : Polynomial K}

theorem axis_ok (σ : ℕ → K) : ModelsCoeffs σ axisPoly (span K) := by
  simpa [axisPoly,span] using (ModelsCoeffs.var σ).prod
    ((ModelsCoeffs.var σ).diff (ModelsCoeffs.const σ 1))

theorem model_ok (σ : ℕ → K) : ModelsCoeffs σ modelPoly (model K) := by
  simpa [modelPoly,model,sq,map_ofNat] using (((ModelsCoeffs.var σ).prod (ModelsCoeffs.var σ)).plus
    ((ModelsCoeffs.var σ).scalar 554)).plus (ModelsCoeffs.const σ 1220)

theorem operator_ok (a b d : ℕ) (h : ModelsCoeffs σ s f) :
    ModelsCoeffs σ (operator a b d s) (GD.twoFactor a b d (span K) (model K) f) := by
  have A := axis_ok σ
  have M := model_ok σ
  simpa [operator,GD.twoFactor] using ((((A.scalar a).prod M).prod h.deriv).diff
    (((A.deriv.scalar b).prod M).prod h)).diff (((A.scalar d).prod M.deriv).prod h)

def anchors (d : ℕ) (s : Series) : List Check.Sum :=
  [minus (Series.sample s d 0) (atom 0),minus (Series.sample s d 1) (atom 1),
   minus (scaleSum (14*1220^2) (atom 4))
     (add (scaleSum (-12*1220-11*4798*1220+554) (atom 0))
       (scaleSum 1220 (Series.sample s.deriv (d-1) 0))),
   minus (scaleSum (14*1775^2) (atom 5))
     (add (scaleSum (12*1775-11*2844*1775+556) (atom 1))
       (scaleSum 1775 (Series.sample s.deriv (d-1) 1)))]

def firstRows (moving : Bool) :=
  let D := Series.slots (dBase moving) (firstLimit moving)
  let F := Series.diff (operator 2 9 1 (.slots 6 10)) D
  ((List.range 13).map fun j => F (0+j)) ++ anchors (firstLimit moving) D

theorem model_deriv : derivative (model K) = 2*X + 554 := by
  simp [model,derivative_pow,map_ofNat]

variable [CharP K 5189]

theorem speeds : c.w = 4798 ∧ c.t = 2844 := by
  have h := c.data.left.speed
  have g := c.data.right.speed
  rw [model_left,model_deriv] at h
  rw [model_right,model_deriv] at g
  norm_num at h g
  have hp : (5189:K) = 0 := CharP.cast_eq_zero _ 5189
  constructor
  · apply mul_left_cancel₀ (show (15860:K) ≠ 0 by
      rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide)
    linear_combination h - 14668*hp
  apply mul_left_cancel₀ (show (23075:K) ≠ 0 by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide)
  linear_combination g - 12642*hp

theorem anchors_ok : Zeroes c.assign (anchors (firstLimit moving) (.slots (dBase moving) (firstLimit moving))) := by
  have hd : (derivative c.D).natDegree ≤ firstLimit moving-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right c.data.dd 1)
  have h := c.data.left.tangent
  have g := c.data.right.tangent
  rw [model_left,model_deriv,c.speeds.1] at h
  rw [model_right,model_deriv,c.speeds.2] at g
  norm_num at h g
  simp only [Zeroes,anchors,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,eval_minus,Check.eval_add,eval_scaleSum,
    c.slot (i := 0) (by decide),c.slot (i := 1) (by decide),c.slot (i := 4) (by decide),
    c.slot (i := 5) (by decide),c.dSeries.sample _ c.data.dd,c.dSeries.deriv.sample _ hd]
  norm_num [coordinate]
  constructor
  · linear_combination h
  linear_combination g

theorem first_ok : Zeroes c.assign (firstRows moving) := by
  have he := (operator_ok 2 9 1 c.uSeries).diff c.dSeries
  apply Zeroes.append _ c.anchors_ok
  apply he.rows (a := 0) (b := 12)
  intro i _ _
  rw [← firstOp,c.data.first,sub_self,coeff_zero]

end J2.TwoTwentyEight.Candidate
