module

public import J2.CubicOrbit.Coefficients

/-! # Certifying the cubic jet and the companion through order sixteen -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {A H G L F : K[X]} {a b c d z : K} {i j n : ℕ}

open J2.Dense
variable {x y z : K} {U V : ℕ → Form}

def first (U : ℕ → Form) (i : ℕ) := step 0 3 (-2) stem U i

def second (U V : ℕ → Form) (i : ℕ) :=
  step 17 (-3) 1 stem V i-17*mult (bin 5) U i

def check (U : ℕ → Form) := (List.range 17).all fun i => (U i).test 61

variable [CharP K 61]

theorem check_eq (x y z : K) (ht : check U = true) (hi : i < 17) :
    Form.eval x y z (U i) = 0 :=
  Form.verified _ _ _ (p := 61) (by decide) (by decide)
    ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

theorem first_eq (h : Balance (1-X) H G L) (hg : U 0 = 1)
    (ht : check (first U) = true) (i : ℕ) (hi : i < 17) :
    Form.eval (H.coeff 1) (H.coeff 2) (H.coeff 3) (U i) = G.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
  by_cases hz : i = 0
  · rw [hz,hg,h.g0,Form.eval_ofNat,Nat.cast_one]
  have he := check_eq (H.coeff 1) (H.coeff 2) (H.coeff 3) ht hi
  have hf : ((1-X)^6*H).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero H,h.h0]
    simp
  rw [first,eval_step 0 3 (-2) hf (eval_stem h) (G := G) (fun j hj => ih j hj (by omega))] at he
  have hv := X_pow_dvd_iff.mp h.first i hi
  rw [theta_sum] at hv
  norm_num only [Int.cast_zero,Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,zero_add,
    neg_mul,← sub_eq_add_neg] at he hv
  have hn := Good.natCast_nonzero (K := K) (p := 61) (show 0 < 2*i by omega) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hn
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hn
  linear_combination hv-he

omit [CharP K 61] in
theorem second_coeff (h : Balance (1-X) H G L) (i : ℕ) :
    (∑ j ∈ Finset.range (i+1), ((17:K)+ -3*j+1*↑(i-j:ℕ))*((1-X)^6*H).coeff j*
      L.coeff (i-j)) = 17*((1-X)^5*G).coeff i := by
  have hv := congrArg (fun p : K[X] => p.coeff i) h.second
  rw [coeff_sub,coeff_ofNat_mul,theta_sum,coeff_ofNat_mul,
    coeff_product _ L,Finset.mul_sum,← Finset.sum_sub_distrib] at hv
  rw [← hv]
  exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)

theorem second_eq (h : Balance (1-X) H G L) (hg : U 0 = 1) (hl : V 0 = 1)
    (ht : check (first U) = true) (hw : check (second U V) = true) (i : ℕ) (hi : i < 17) :
    Form.eval (H.coeff 1) (H.coeff 2) (H.coeff 3) (V i) = L.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
  by_cases hz : i = 0
  · rw [hz,hl,h.l0,Form.eval_ofNat,Nat.cast_one]
  have he := check_eq (H.coeff 1) (H.coeff 2) (H.coeff 3) hw hi
  have hf : ((1-X)^6*H).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero H,h.h0]
    simp
  rw [second,Form.eval_sub,Form.eval_mul,Form.eval_ofNat,eval_step _ _ _ hf (eval_stem h)
    (G := L) (fun j hj => ih j hj (by omega)),
    eval_mult (fun j _ => eval_bin ..) (fun j hj => first_eq h hg ht j (by omega))] at he
  push_cast at he
  rw [second_coeff h i] at he
  have hn := Good.natCast_nonzero (K := K) (p := 61) (show 0 < 17+i by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hn
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hn
  linear_combination he

def gaps (U V : ℕ → Form) := [U 14,U 15,U 16,V 11,V 12,V 13,V 14,V 15,V 16]

def vanishes (x y z : K) (l : List Form) := ∀ f ∈ l, Form.eval x y z f = 0

theorem gap_eq (h : Balance (1-X) H G L) (hg : U 0 = 1) (hl : V 0 = 1)
    (ht : check (first U) = true) (hw : check (second U V) = true) :
    vanishes (H.coeff 1) (H.coeff 2) (H.coeff 3) (gaps U V) := by
  intro f hf
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact (first_eq h hg ht _ (by decide)).trans (coeff_eq_zero_of_natDegree_lt
        (h.dg.trans_lt (by decide)))
    | exact (second_eq h hg hl ht hw _ (by decide)).trans (coeff_eq_zero_of_natDegree_lt
        (h.dl.trans_lt (by decide)))

def join : List Form → List Code → Form
  | f::fs,u::us => Form.input u*f+join fs us
  | [],_ => 0
  | _::_,[] => 0

omit [CharP K 61] in
theorem join_zero {fs : List Form} (h : vanishes x y z fs) (ws : List Code) :
    Form.eval x y z (join fs ws) = 0 := by
  induction fs generalizing ws with
  | nil => rw [join,Form.eval_ofNat,Nat.cast_zero]
  | cons f fs ih =>
    cases ws with
    | nil => rw [join,Form.eval_ofNat,Nat.cast_zero]
    | cons u us =>
      rw [join,Form.eval_add,Form.eval_mul,h _ List.mem_cons_self,mul_zero,zero_add]
      exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) us

theorem consequence {fs : List Form} (h : vanishes x y z fs) {ws : List Code} {f : Form}
    (ht : (f+join fs ws).test 61 = true) :
    Form.eval x y z f = 0 := by
  have he := Form.verified x y z (by decide : 0 < 61) (by decide) ht
  rwa [Form.eval_add,join_zero h,add_zero] at he

end J2.CubicOrbit
