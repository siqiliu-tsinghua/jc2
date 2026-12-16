module

public import J2.FiveRows.Value

/-! # Two additional linear equations on the fifth row when rows one through four vanish -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing FoldPlane Residue

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}
variable {V : Board (ResidueField O)} {P : Plane K}

def Flat (T : Board K) : Prop := ∀ k m, 0 < m → m ≤ 4 → T 6 k m = 0

def vanishes (T : Board K) (a : ℕ) : Prop :=
  (∑ i ∈ Finset.range 8, T 6 i 5 * (a:K)^i) = 0

def atRoot (a : ℕ) := decide (((List.range 4).map fun k =>
  (start 5 k : ZMod 199)*(a : ZMod 199)^k).sum = 0)

theorem red_form (g : RedBoard O T V) (r m : ℕ) (hm : m ≤ limit r)
    (he : ∀ k, f.coeff k = T r k m) :
    ∃ F, RedPoly O f F ∧ ∀ k, F.coeff k = V r k m := by
  obtain ⟨F,hF⟩ := RedPoly.of_integral (A := O) (f := f) fun k => by
    rw [he k]; exact (g _ _ _ hm).mem
  exact ⟨_,hF,fun k => (hF.coeff k).eq (g r k m hm) (he k)⟩

theorem at_cubic [CharP K 199] (h : ∀ k, f.coeff k = (start 5 k : K)) {a : ℕ}
    (ha : atRoot a = true) : f.eval (a:K) = 0 := by
  have hd : f.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [h,start,List.getElem?_eq_none (by change 4 ≤ k; omega)]
    simp
  have ht := of_decide_eq_true ha
  rw [list_range] at ht
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp_rw [h]
  simpa only [map_mul,map_pow,map_natCast,map_sum,map_zero] using
    congrArg (ZMod.castHom (dvd_refl 199) K) ht

theorem Sheet.degenerate [IsAlgClosed K] [CharP (ResidueField O) 199]
    (h : Sheet T f 1) (g : RedBoard O T V) (hv : Reduced V) (hf : Flat V) :
    ∀ a, atRoot a = true → vanishes V a := by
  obtain ⟨P,W,hc,hp,hw⟩ := h.contact
  obtain ⟨F,hF,hf'⟩ := red_form g 5 0 (by decide) (fun k => (h.root k).symm)
  have hg : ∀ k, F.coeff k = (start 5 k : ResidueField O) :=
    fun k => (hf' k).trans (hv.corner 5 k)
  have h₀ : F.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero,hg]; simp [start,roots]
  have hn : F ≠ 0 := fun he => h₀ (by rw [he,eval_zero])
  have hd (k : ℕ) : (border W).coeff k = T 8 k 0 := (tab_border W k).trans (hw k 0 (by decide))
  obtain ⟨D,hD,_⟩ := red_form g 8 0 (by decide) hd
  obtain ⟨S,hS,hs⟩ := red_form g 6 5 (by decide) (f := coeffX P 5)
    (fun k => (coeffX_coeff _ _ _).trans (hp k 5 (by decide)))
  have h2 : (2:Polynomial (ResidueField O)) ≠ 0 := by
    rw [← map_ofNat (C : ResidueField O →+* Polynomial (ResidueField O))]
    exact C_ne_zero.mpr (by simpa using nonzero_nat (K := ResidueField O) (n := 2) (by decide))
  have hsmall (i : ℕ) (hi : 0 < i) (hi' : i < 5) : RedPoly O (coeffX P i) 0 := by
    apply RedPoly.of_coeff
    intro k
    rw [coeffX_coeff,← tab,hp _ _ (by omega),coeff_zero,← hf k i hi (by omega)]
    exact g _ _ _ (by change i ≤ 9; omega)
  have hint (i : ℕ) (hi : i < 3) : Present O (coeffX W i) := by
    obtain ⟨u,hu,_⟩ := red_form g 8 i (by change i ≤ 6; omega) (f := coeffX W i)
      (fun k => (coeffX_coeff _ _ _).trans (hw k i (by omega)))
    exact ⟨u,hu⟩
  obtain ⟨M,hM,hm⟩ := hc.fifth h2 hF hn hsmall hS hint hD
  have ht := ((hF.pow 2).theta hD 18 8).eq
    (((RedPoly.ofNat O 2).mul ((RedPoly.var O).pow 11)).mul (hF.pow 3)) (h.theta hd)
  rw [hM] at ht
  have hb : S.natDegree ≤ 7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hs]
    exact not_ne_iff.mp fun he => by
      have := cell_spec.mp (hv.sparse _ _ _ (by decide) he)
      omega
  intro a ha
  have he := fifth_value hn h₀ ht hm (at_cubic hg ha)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hb)] at he
  simpa only [vanishes,hs] using he

structure Complete (T : Board K) : Prop extends Reduced T where
  extra : Flat T → vanishes T 92 ∧ vanishes T 139

theorem Sheet.complete [IsAlgClosed K] [CharP (ResidueField O) 199]
    (h : Sheet T f 1) (ha : AtAngle O f) :
    ∃ V : Board (ResidueField O), Complete V := by
  obtain ⟨U,V,hu,hg,hv⟩ := h.projective ha
  exact ⟨_,hv,fun ht => ⟨hu.degenerate hg hv ht 92 (by decide +kernel),
    hu.degenerate hg hv ht 139 (by decide +kernel)⟩⟩

end J2.FiveRows
