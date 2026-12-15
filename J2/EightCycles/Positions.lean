module

public import J2.EightCycles.Independence
public import J2.GD.OrbitCubic.Positions

/-! # Specializing the eight orbit positions and their squared amplitudes -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD Good Poles IsLocalRing Opposite

open scoped Classical
variable {K : Type*} [Field K] [CharZero K] {f L S : Polynomial K} {x c t : K}

theorem positions [IsAlgClosed K] (h : Clock 5 3 f S c) (ho : Orbits f L 3 0)
    (hf : f.Monic) (hl : masses L = [1,1,1,1,1,1,1,1]) :
    L.Monic ∧ L.natDegree = 8 ∧ ∃ x : K, ∃ A : ValuationSubring K,
      x ≠ 0 ∧ CharP (ResidueField A) 97 ∧ RedPoly A (scaled x 8 L) (model (ResidueField A)) := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  have hd : L.natDegree = 8 := by rw [← masses_total,hl]; rfl
  have hs : L.Separable := by
    classical
    apply (nodup_roots_iff_of_splits ho.ne (IsAlgClosed.splits _)).mp
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hh
    have ht := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega :
      0 < L.rootMultiplicity z),rfl⟩
    simp [hl] at ht
    omega
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet h (by decide) (by omega) hm hs (k := 13) (by decide)
    (by rw [ho.total,hd]) (by decide)
  have hn : L.reverse.coeff 8 ≠ 0 := by
    rw [coeff_reverse,hd,revAt_le (by decide)]
    exact (coeff_zero_eq_eval_zero L).trans_ne ho.nz
  have hf' := (le_natDegree_of_ne_zero hn).antisymm ((reverse_natDegree_le L).trans_eq hd)
  obtain ⟨x,u,hx,hu,hp⟩ := parameters hT hf'.symm (by omega)
  obtain ⟨A,hA,hr⟩ := place hu
  exact ⟨hm,hd,x,A,hx,hA,normalized hr hx hd hp⟩

omit [CharZero K] in
theorem eval_scaled (hx : x ≠ 0) (L : K[X]) (z : K) :
    (Good.dilate x L).eval (z/x) = L.eval z := by
  change (L.comp (C x*X)).eval _ = _
  rw [eval_comp,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ hx]

omit [CharZero K] in
theorem scaled_weight (hx : x ≠ 0) (L : K[X]) (z : K) :
    weight (scaled x 8 L) (z/x) = weight L z / x^23 := by
  rw [weight,scaled,derivative_C_mul,derivative_dilate,eval_mul,eval_mul,eval_C,eval_C,
    eval_scaled hx,weight]
  field_simp

theorem nonvanishing [IsAlgClosed K] (h : Clock 5 3 f S c) (ho : Orbits f L 3 0)
    (hf : f.Monic) (hl : masses L = [1,1,1,1,1,1,1,1]) (ht : t ≠ 0)
    {W : K → K} (hs : (∑ a ∈ L.roots.toFinset, W a) = 0)
    (hw : ∀ a ∈ L.roots.toFinset, W a^2*weight L a = t) : False := by
  obtain ⟨hm,hd,x,A,hx,hA,hr⟩ := positions h ho hf hl
  obtain ⟨d,he⟩ := IsAlgClosed.exists_pow_nat_eq (x^23/t) (by decide : 0 < 2)
  have hn : L.roots.toFinset.card = 8 := by
    simpa [masses] using (show (masses L).length = 8 by rw [hl]; rfl)
  have hi : Set.InjOn (fun i : K => i/x) L.roots.toFinset := by
    intro i _ j _ h
    exact (div_left_inj' hx).mp h
  have ha (i : K) (hi : i ∈ L.roots.toFinset) : (scaled x 8 L).IsRoot (i/x) := by
    rw [Multiset.mem_toFinset,mem_roots hm.ne_zero,IsRoot] at hi
    rw [IsRoot,scaled,eval_mul,eval_scaled hx,hi,mul_zero]
  have hb (i : K) (hi : i ∈ L.roots.toFinset) :
      (W i*d)^2*weight (scaled x 8 L) (i/x) = 1 := by
    rw [scaled_weight hx,mul_pow,he]
    have h₁ := hw i hi
    field_simp
    linear_combination h₁
  obtain ⟨u,v,hu,hr,hv,he⟩ := specialize hr (scaled_monic hx hd hm) regular
    (a := fun i => i/x) (b := fun i => W i*d) ha hi hb (by rw [← Finset.sum_mul,hs,zero_mul])
  exact independent (Finset.card_pos.mp (by omega)) hu hr hv he

end J2.EightCycles
