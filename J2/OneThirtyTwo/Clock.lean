module

public import J2.OneThirtyTwo.Focus
public import J2.HundredEight.FourTerminal
public import J2.Local.GridTree

/-! # Two orbits of three simple roots in degree (99,132) -/

@[expose] public section
noncomputable section
namespace J2.OneThirtyTwo
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {a b d e l : ℕ} {f S : Polynomial K} {c : K}

theorem slope (h : ChildStep 3 4 3 2 6 a b d e l)
    (ht : Sieve.survives 3 4 6 d e l = true) :
    a = 1 ∧ b = 3 ∧ d = 3 ∧ e = 5 := by
  have check : Sieve.children 3 4 3 2 6
      (fun d e l => Sieve.survives 3 4 6 d e l && decide (¬(d = 3 ∧ e = 5))) = false := by
    decide +kernel
  have he : d = 3 ∧ e = 5 := by
    by_contra hn
    exact Bool.noConfusion (check.symm.trans (h.accept (by simp [ht,hn])))
  have := h.weight
  have := h.source
  omega

theorem six (h : Chart P Q 3 4 3 2 6) :
    Tie P Q 3 4 6 1 3 ∧ Cut 3 4 3 2 6 1 3 3 5 ∧
      ∃ H, Split P Q H 3 4 6 1 3 ∧ (col H).Separable := by
  classical
  obtain ⟨a,b,t⟩ := h.tie
  obtain ⟨d,e,u⟩ := h.cut t
  rcases u.bound.eq_or_lt with he|he
  · exact absurd (u.terminal he (h.critical t u he) h.bound (by decide)) (by decide)
  obtain ⟨H,hh⟩ := h.split t u he
  have hm (z : K) : (col H).rootMultiplicity z ≠ 6 := by
    intro hz
    have := hh.integer t.bp t.coprime h.kp hz
    have := u.weight
    have := u.dp
    have := t.ap
    omega
  obtain ⟨w,l,v,_,hc⟩ := h.descend t u he hh hm
  obtain ⟨rfl,rfl,rfl,rfl⟩ := slope v (hc.survives v.smaller.le)
  refine ⟨t,u,H,hh,(nodup_roots_iff_of_splits (hh.col_ne t.bp)
    (IsAlgClosed.splits _)).mp (Multiset.nodup_iff_count_le_one.mpr ?_)⟩
  intro z
  rw [count_roots]
  by_contra! hl
  have hc := h.child t u hh z rfl (by omega)
  have hk := (order_le_degree (col H) z).trans_eq (hh.degree t.bp)
  by_cases hz : z = 0
  · subst z
    have hmod : (col H).rootMultiplicity 0 ≡ 6 [MOD 3] := by
      rw [row_order_zero]
      exact hh.column_class t.coprime (coeff_natTrailingDegree_ne_zero.mpr (hh.col_ne t.bp))
    have ht := hc.gridTree ((grid_one P).zero_child t.first) ((grid_one Q).zero_child t.second) hk
    have := hm 0
    unfold Nat.ModEq at hmod
    rw [show (col H).rootMultiplicity 0 = 3 by omega] at ht
    exact absurd ht (by decide +kernel)
  · have hb := ((hh.column_gaps t.coprime).order_bound hz).trans_eq (hh.degree t.bp)
    have ht := hc.survives hk
    rw [show (col H).rootMultiplicity z = 2 by omega] at ht
    exact absurd ht (by decide +kernel)

omit [IsAlgClosed K] in
theorem clock_factor (h : Clock 5 3 f S c) (hd : f.natDegree = 6) (hs : f.Separable) :
    ∃ L : Polynomial K, L.natDegree = 4 ∧ 2*L*derivative f-3*f*derivative L = C c := by
  have he := h.eqn
  norm_num at he
  have ht : f ∣ S*derivative f := by
    have hh : f ∣ 5*(S*derivative f) :=
      ⟨3*derivative S+C c,by linear_combination he⟩
    have hn : IsUnit (5:Polynomial K) := by
      rw [← map_ofNat (C : K →+* Polynomial K) 5]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (5:K) ≠ 0)).map C
    exact hn.dvd_mul_left.mp hh
  obtain ⟨L,hL⟩ := (show IsCoprime f (derivative f) from hs).dvd_of_dvd_mul_right ht
  have hh := natDegree_mul h.nz (right_ne_zero_of_mul (hL ▸ h.nonzero))
  rw [← hL,hd] at hh
  have := h.degree (by omega) (by omega)
  refine ⟨L,by omega,?_⟩
  rw [hL,derivative_mul] at he
  apply mul_left_cancel₀ h.nz
  linear_combination he

def cluster (u : K) : Polynomial K := X^3 - C u

omit [IsAlgClosed K] in
theorem middle (h : Clock 5 3 f S c) (hd : f.natDegree = 6) (hs : f.Separable)
    (hg : ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 6 → f.coeff i = 0) :
    f.coeff 0 ≠ 0 ∧ f.coeff 3^2 = 6*f.coeff 0*f.coeff 6 := by
  obtain ⟨L,hL,he⟩ := clock_factor h hd hs
  rw [mul_assoc,mul_assoc (3:Polynomial K)] at he
  have val (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) he
  have e₀ := val 0
  have e₃ := val 3
  have e₆ := val 6
  have hl (i : ℕ) (hi : 4 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₃ e₆
  simp (disch := decide) only [hg,hl,mul_zero,zero_mul,add_zero,zero_add] at e₀ e₃ e₆
  have h₀ : f.coeff 0 ≠ 0 := fun hz => h.source (by simpa [hz] using e₀.symm)
  have h₁ : L.coeff 1 ≠ 0 := fun hz => h.source (by simpa [hz] using e₀.symm)
  refine ⟨h₀,mul_left_cancel₀ h₁ ?_⟩
  linear_combination (1/3)*f.coeff 3*e₃ - (2/3)*f.coeff 0*e₆

theorem two_orbits (h : Clock 5 3 f S c) (hd : f.natDegree = 6) (hs : f.Separable)
    (hg : ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 6 → f.coeff i = 0) :
    ∃ u v D : K, u ≠ 0 ∧ v ≠ 0 ∧ D ≠ 0 ∧ u ≠ v ∧ (u+v)^2 = 6*u*v ∧
      f = C D*(cluster u*cluster v) := by
  have hD : f.coeff 6 ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h.nz
  obtain ⟨h₀,he⟩ := middle h hd hs hg
  have hf : f = C (f.coeff 0)+C (f.coeff 3)*X^3+C (f.coeff 6)*X^6 := by
    ext i
    simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow]
    by_cases h₁ : i = 0
    · simp [h₁]
    by_cases h₂ : i = 3
    · simp [h₂]
    by_cases h₃ : i = 6
    · simp [h₃]
    simp [h₁,h₂,h₃,hg i h₁ h₂ h₃]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree h.nz,hd]; decide)
  have ht := hz.eq_zero
  conv_lhs at ht => rw [hf]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at ht
  let u := z^3
  let v := -f.coeff 3/f.coeff 6-u
  have hv : f.coeff 6*(u+v) = -f.coeff 3 := by
    unfold v
    rw [add_sub_cancel,mul_div_cancel₀ _ hD]
  have hw : f.coeff 0 = f.coeff 6*(u*v) := by
    have h₁ : u^2 = z^6 := by rw [show u = z^3 from rfl,← pow_mul]
    change f.coeff 0+f.coeff 3*u+f.coeff 6*z^6 = 0 at ht
    linear_combination ht-u*hv+f.coeff 6*h₁
  have hn : u*v ≠ 0 := right_ne_zero_of_mul (hw ▸ h₀)
  have hh : (u+v)^2 = 6*u*v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hD)
    linear_combination (f.coeff 6*(u+v)-f.coeff 3)*hv+he+6*f.coeff 6*hw
  refine ⟨u,v,f.coeff 6,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,hD,?_,hh,?_⟩
  · intro huv
    apply hn
    rw [huv] at hh ⊢
    linear_combination (-1/2)*hh
  · have h₃ : f.coeff 3 = -(f.coeff 6*(u+v)) := by rw [hv,neg_neg]
    conv_lhs => rw [hf,hw,h₃]
    simp only [map_mul,map_neg,map_add,cluster]
    ring

end J2.OneThirtyTwo
