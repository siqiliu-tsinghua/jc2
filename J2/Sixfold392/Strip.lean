module

public import J2.Sixfold392.Cost

/-! # A basis for each of the two spaces of remainders -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def Strip (V : Plane K) (d a b c : K) (e i : ℕ) (M : Plane K) : Prop :=
  Band (x K^i*M) e d a b c ∧
  ∀ {P : Plane K}, Built V d e P → Built V d e (x K^i*M+P)

theorem Strip.add {M N : Plane K} (hm : Strip V d a b c e i M)
    (hn : Strip V d a b c e i N) : Strip V d a b c e i (M+N) := by
  rw [Strip,mul_add]
  refine ⟨?_,fun {_} h => by rw [add_assoc]; exact hm.2 (hn.2 h)⟩
  refine ⟨⟨?_,?_⟩,hm.1.high.add hn.1.high⟩
  · rw [map_add]; exact hm.1.left.add hn.1.left
  · rw [stem,map_add,map_add]; exact hm.1.right.add hn.1.right

theorem strip_one (hv : Band V 1 d a b c) (he : e = 6 ∨ e = 7) {o : Bool}
    (hs : ⟨i,j,o⟩ ∈ cells e) (z : K) :
    Strip V d a b c e i (MvPolynomial.C z*part V d ⟨i,j,o⟩) :=
  ⟨band_term hv he hs _,fun {_} h => h.add hs _⟩

theorem Band.strip (h : Band (x K^i*T) e d a b c) (he : e = 6 ∨ e = 7)
    (ha : a ≠ 0) (hv : Band V 1 d a b c) (hb : border V = X*(X-C a))
    (hi : 5 ≤ i) (ht : border T ≠ 0) :
    ∃ M, Strip V d a b c e i M ∧ border M = border T := by
  obtain ⟨f,hf,hd⟩ := h.layers ha ht (l := small e i) (r := large e i)
    (by unfold small; omega) (by unfold large; omega)
  have hl := lip (k := 2) (e := e) h.high ht
  rw [hd] at hl
  rcases allowed (k := f.natDegree) he hi (by omega) with ⟨heq,hk,hs⟩|⟨heq,hk,hs,hk'⟩
  · refine ⟨_,strip_one hv he hs (f.coeff 0),?_⟩
    simp only [part,Bool.false_eq_true,ite_false,map_mul,map_pow,border_C,hb]
    rw [hf,← eq_C_of_natDegree_eq_zero hk,heq,mul_pow]
    ring
  have hy : border (liftY i d) = X := by unfold liftY; split <;> simp
  by_cases hf₀ : f.natDegree = 0
  · refine ⟨_,strip_one hv he hs (f.coeff 0),?_⟩
    simp only [part,ite_true,map_mul,map_pow,border_C,hb,hy]
    rw [hf,← eq_C_of_natDegree_eq_zero hf₀,heq,mul_pow,pow_succ]
    ring
  refine ⟨_,(strip_one hv he hs (f.coeff 0+a*f.coeff 1)).add
    (strip_one hv he (hk' hf₀) (f.coeff 1)),?_⟩
  simp only [part,Bool.false_eq_true,ite_false,ite_true,map_add,map_mul,map_pow,border_C,hb,hy]
  rw [hf,heq]
  conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hk]
  rw [pow_succ,mul_pow,pow_succ]
  ring


theorem Band.built (h : Band P e d a b c) (he : e = 6 ∨ e = 7) (ha : a ≠ 0)
    (hv : Band V 1 d a b c) (hb : border V = X*(X-C a)) (hd : x K^5 ∣ P) :
    Built V d e P := by
  suffices ∀ i, 5 ≤ i → ∀ P : Plane K, Band P e d a b c → x K^i ∣ P → Built V d e P from
    this 5 le_rfl P h hd
  intro i
  induction hn : 4*e-i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro hi P hp hp'
    by_cases hz : P = 0
    · rw [hz]; exact build_zero
    obtain ⟨j,T,rfl,ht⟩ := first_nonzero_row hz
    have hij : i ≤ j := by
      by_contra! ht'
      have hz' := x_dvd_entry hp' ht' (border T).natDegree
      rw [entry_row,coeff_natDegree] at hz'
      exact leadingCoeff_ne_zero.mpr ht hz'
    obtain ⟨M,hm,hM⟩ := hp.strip he ha hv hb (by omega) ht
    have hd := hp.sub hm.1
    have hD : x K^(j+1) ∣ x K^j*T-x K^j*M := by
      rw [← mul_sub,pow_succ]
      exact mul_dvd_mul_left _ (x_dvd (by rw [map_sub,hM,sub_self]))
    rw [← add_sub_cancel (x K^j*M) (x K^j*T)]
    apply hm.2
    by_cases hh : x K^j*T-x K^j*M = 0
    · rw [hh]; exact build_zero
    obtain ⟨l,S,hS,hs⟩ := first_nonzero_row hh
    have hjl : j+1 ≤ l := by
      by_contra! hl
      rw [hS] at hD
      have hz' := x_dvd_entry hD hl (border S).natDegree
      rw [entry_row,coeff_natDegree] at hz'
      exact leadingCoeff_ne_zero.mpr hs hz'
    have hl := lip (k := 2) (e := e) (i := l) (T := S) (hS ▸ hd.high) hs
    exact ih _ (by omega) (j+1) rfl (by omega) _ hd hD

end J2.Sixfold392
