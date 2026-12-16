module

public import J2.AxisEight.Input

/-! # Transport of the first three corrections along a quadratic vector field -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {J j h a b c d e : K}
    {A B F G H I M N T R W L : K[X]} {k i n m : ℕ}

/-- Infinitesimal changes keeping the density x^6 fixed. -/
def act (R : K[X]) (i : ℕ) (A : K[X]) := 6*R*derivative A-i*derivative R*A
def push (R : K[X]) (i : ℕ) (A : K[X]) := act R i A + 6*derivative R*A

def thrice (R : K[X]) (i : ℕ) (F H M : K[X]) :=
  3*M-3*act R i H+act R i (act R (i+1) F)

omit [CharZero K] in
theorem push_br (i l : ℕ) (R A B : Polynomial K) :
    push R (i+l+1) (br (i+1) (l+1) A B) =
    br i (l+1) (act R (i+1) A) B + br (i+1) l A (act R (l+1) B) := by
  simp only [br,push,act,map_sub,map_add,derivative_mul,derivative_natCast,
    derivative_one,derivative_ofNat,Nat.cast_add,Nat.cast_one]
  ring

omit [CharZero K] in
theorem push_add (R : K[X]) (i : ℕ) (A B : K[X]) :
    push R i (A+B) = push R i A + push R i B := by
  simp only [push,act,map_add]
  ring

omit [CharZero K] in
theorem transported (hr : Rows A B (act R 3 A) (act R 4 B) H I M N j 0 0 0) :
    variation 3 A B (thrice R 1 (act R 3 A) H M) (thrice R 2 (act R 4 B) I N) = 0 := by
  let F := act R 3 A
  let G := act R 4 B
  have h₁ : push R 5 (C 0) =
      br 1 4 (act R 2 F) B + br 2 3 F G +
      (br 2 3 F G + br 3 2 A (act R 3 G)) := by
    rw [← hr.first,variation,push_add]
    exact congrArg₂ (·+·) (push_br 1 3 R F B) (push_br 2 2 R A G)
  have h₂ : push R 4 0 =
      br 0 4 (act R 1 H) B + br 1 3 H G +
      (br 2 2 F I + br 3 1 A (act R 2 I)) + push R 4 (br 2 3 F G) := by
    rw [← hr.second,variation,push_add,push_add]
    exact congrArg (· + push R 4 (br 2 3 F G))
      (congrArg₂ (·+·) (push_br 0 3 R H B) (push_br 2 1 R A I))
  have h₃ : push R 4 (push R 5 (C 0)) =
      variation 3 A B (act R 1 (act R 2 F)) (act R 2 (act R 3 G))+
      3*push R 4 (br 2 3 F G) := by
    rw [h₁,push_add,push_add,push_add,variation,push_br 0 3,push_br 2 1,push_br 1 2]
    change br 0 4 _ _ + br 1 3 _ G + _ + (_ + (br 2 2 F _ + _)) = _
    ring
  rw [show (0 : K[X]) = 3*0-3*push R 4 0+push R 4 (push R 5 (C 0)) by simp [push,act],h₃,h₂,← hr.third]
  change variation 3 A B (thrice R 1 F H M) (thrice R 2 G I N) =
    3*(variation 3 A B M N + br 2 2 F I + br 1 3 H G) - _ + _
  simp only [variation,thrice,br,map_add,map_sub,derivative_mul,derivative_ofNat]
  norm_num
  ring

theorem drop (ha : A.natDegree = 24) (hm : 0 < m) (hr : L.natDegree = m*8)
    (hb : (br 3 m A L).natDegree ≤ 24+n)
    (hw : (br 3 m A W).natDegree ≤ 24+n) :
    ∃ (a : K) (U : K[X]), U.natDegree ≤ n+1 ∧ W = U+C a*L := by
  obtain ⟨a,hd⟩ := remove_top hr (by omega) W
  refine ⟨a,_,?_,(sub_add_cancel W (C a*L)).symm⟩
  have ht := (natDegree_sub_le _ _).trans
    (max_le hw ((natDegree_C_mul_le a _).trans hb))
  rw [← br_sub] at ht
  by_contra! h
  have hu := br_degree (i := 3) (l := m)
    (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
    (ne_zero_of_natDegree_gt h) (by rw [ha]; omega)
  omega

theorem act_degree (hr : R.natDegree ≤ 2) (ha : A.natDegree ≤ n) (hn : 0 < n) (i : ℕ) :
    (act R i A).natDegree ≤ n+1 := by
  unfold act
  have := natDegree_derivative_le A
  have := natDegree_derivative_le R
  rw [← C_eq_natCast]
  compute_degree!
  omega

theorem Window.first (h : Window A B F G H I M N j) :
    ∃ (R : K[X]) (a : K), R.natDegree = 2 ∧ F = act R 3 A ∧ G = act R 4 B+C a*A := by
  obtain ⟨W,hw,hv⟩ := cramer (m := 6) (by decide : 1 ≤ 3) rfl h.jn h.angle.angle
    (h.angle.first.trans (show C 0 = C j*0 by simp))
  norm_num at hw hv
  have hb : br 3 6 A (A^2) = 0 := by
    simp only [br,derivative_pow,Nat.cast_ofNat,map_ofNat]
    ring
  obtain ⟨a,T,ht,hT⟩ := drop h.da (by decide : 0 < 6) (L := A^2)
    (by rw [natDegree_pow,h.da]) (n := 1) (by simp [hb])
    (by rw [show br 3 6 A W = -(6*F) by linear_combination hw,natDegree_neg,
          ← map_ofNat C]
        exact (natDegree_C_mul_le ..).trans h.df.le)
  let R := C (6:K)⁻¹*T
  have hr : T = 6*R := by
    unfold R
    rw [← map_ofNat C,← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  have hs : 3*C (a*j/3) = C a*C j := by
    rw [← map_ofNat C,← map_mul,← map_mul,mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
  have ha := h.angle.angle
  rw [hT,hr] at hw hv
  simp only [br,map_add,derivative_mul,derivative_pow,derivative_C,derivative_ofNat] at hw hv ha
  norm_num [map_ofNat] at hw hv ha
  have hf : F = act R 3 A := by
    apply mul_left_cancel₀ (show (6:K[X]) ≠ 0 by norm_num)
    simp only [act,Nat.cast_ofNat]
    linear_combination hw
  have hR : R.natDegree ≤ 2 := (natDegree_C_mul_le ..).trans ht
  refine ⟨R,a*j/3,?_,hf,?_⟩
  · apply Nat.le_antisymm hR
    by_contra! hh
    have h₁ := natDegree_derivative_le R
    have h₂ := natDegree_derivative_le A
    have h₃ := h.da
    have hd : (act R 3 A).natDegree ≤ 24 := by
      simp only [act,Nat.cast_ofNat]
      compute_degree!
      omega
    rw [← hf,h.df] at hd
    omega
  apply mul_left_cancel₀ (show (6:K[X]) ≠ 0 by norm_num)
  simp only [act,Nat.cast_ofNat]
  linear_combination hv + 2*C a*A*ha - 2*A*hs

/-- A quartic vector field and a constant are the only freedoms
left in the cubic component of the transported third row. -/
theorem Window.response (h : Window A B F G H I M N j) :
    ∃ (R T : K[X]) (c : K), R.natDegree = 2 ∧ T.natDegree ≤ 4 ∧
      F = act R 3 A ∧ 4*thrice R 1 F H M = -br 3 4 A T-C c := by
  obtain ⟨R,a,hr,rfl,rfl⟩ := h.first
  have ht := transported h.angle.shear
  obtain ⟨W,hw,_⟩ := cramer (m := 4) (by decide : 3 ≤ 3) rfl h.jn h.angle.angle
    (ht.trans (show (0:K[X]) = C j*0 by simp))
  norm_num at hw
  have hd : (thrice R 1 (act R 3 A) H M).natDegree ≤ 27 := by
    have ha := act_degree hr.le h.dh (by decide) 1
    have hb := act_degree hr.le (act_degree hr.le h.df.le (by decide) 2) (by decide) 1
    have hm := h.dm
    unfold thrice
    apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) hb
    all_goals rw [← map_ofNat C]; apply (natDegree_C_mul_le ..).trans; assumption
  obtain ⟨a,T,ht,hT⟩ := drop h.da (by decide : 0 < 4) h.db
    (n := 3) (by simp [h.angle.angle])
    (by rw [← neg_neg (br 3 4 A W),← hw,natDegree_neg,← map_ofNat C]
        exact (natDegree_C_mul_le ..).trans hd)
  refine ⟨R,T,a*j,hr,ht,rfl,?_⟩
  have ha := h.angle.angle
  rw [hT] at hw
  simp only [br,map_add,derivative_C_mul] at hw ha ⊢
  rw [map_mul]
  linear_combination hw-C a*ha

end J2.AxisEight
