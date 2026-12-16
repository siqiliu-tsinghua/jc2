module

public import J2.Critical.Lift

/-! # A factor bound after specialization on a smooth branch -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {R : Subalgebra ℤ K} {c a b d t : K} {i j k n m : ℕ}
    {f g h : K[X]} {F G H : (ResidueField O)[X]}
variable {P Q L A B : Plane K} {U V : Plane (ResidueField O)}

theorem coeff_mem (hp : RedPlane O P U) (c : K) (hc : c ∈ P.coeffs) : c ∈ O := by
  obtain ⟨m,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  have ht := (hp.coeff (m 0) (m 1)).mem
  rwa [entry,idx_eta] at ht

theorem finite_ring (hp : RedPlane O P U) (hq : RedPlane O Q V) (ha : a ∈ O) (hd : d ∈ O) :
    ∃ R : Subalgebra ℤ K, R.FG ∧ (∀ c ∈ R, c ∈ O) ∧
      ∀ i, (track (lift P a d i) Q).coeff i ∈ R := by
  classical
  let T := insert a (insert d (P.coeffs ∪ Q.coeffs))
  let R := Algebra.adjoin ℤ (↑T : Set K)
  let S : Subalgebra ℤ K := { O.toSubring.toSubsemiring with
    algebraMap_mem' := fun i => intCast_mem O i }
  have h : R ≤ S := by
    apply Algebra.adjoin_le
    intro c hc
    change c ∈ O
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_union] at hc
    rcases hc with rfl|rfl|h|h
    · exact ha
    · exact hd
    · exact coeff_mem hp _ h
    exact coeff_mem hq _ h
  let φ := R.val.toRingHom
  have ht : (↑T : Set K) ⊆ Set.range φ :=
    fun c hc => ⟨⟨c,Algebra.subset_adjoin hc⟩,rfl⟩
  obtain ⟨p,hp'⟩ : P ∈ Set.range (MvPolynomial.map φ) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (fun c hc => ht (by simp [T,hc]))
  obtain ⟨q,hq'⟩ : Q ∈ Set.range (MvPolynomial.map φ) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (fun c hc => ht (by simp [T,hc]))
  obtain ⟨u,hu⟩ := ht (show a ∈ (↑T : Set K) by simp [T])
  obtain ⟨v,hv⟩ := ht (show d ∈ (↑T : Set K) by simp [T])
  refine ⟨R,Subalgebra.fg_def.mpr ⟨_,T.finite_toSet,rfl⟩,fun _ hc => h hc,?_⟩
  intro i
  have he := coeff_map (p := track (lift p u v i) q) φ i
  rw [track_map,lift_map,hp',hq',hu,hv] at he
  rw [he]
  exact Subtype.property _

/-- If AB equals a scalar times x^n times a unit on the smooth branch P,
    any nonzero specialization of B there has order at most n. -/
theorem factor [IsAlgClosed K] {W : Plane K} {D E M : Plane (ResidueField O)}
    {α δ : ResidueField O}
    (hs : Simple P a d) (hp : RedPlane O P U) (ha : Red O a α) (hd : Red O d δ)
    (hs' : Simple U α δ) (hA : RedPlane O A D) (hB : RedPlane O B E) (hW : RedPlane O W M)
    (hc : c ≠ 0) (hunit : (border M).eval α ≠ 0)
    (he : P ∣ A*B-MvPolynomial.C c*(x K^n*W))
    (hm : n < k) (hz : ∀ j < k, (track (lift U α δ k) E).coeff j = 0)
    (hk : (track (lift U α δ k) E).coeff k ≠ 0) : False := by
  obtain ⟨R,hR,ho,hp'⟩ := finite_ring hp hA ha.mem hd.mem
  refine order_bound hR ho (fun i => track (lift P a d i) A) (fun i => track (lift P a d i) B)
    (fun i => track (lift P a d i) W) hp' (fun _ _ => hs.stable A) hc hm ?_ ?_
  · intro i j hj
    have hh := (hs.close i).trans (map_dvd (track (lift P a d i)) he)
    rw [map_sub,map_mul,map_mul,track_C,map_mul,map_pow,track_x] at hh
    exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp hh _ (by omega))
  intro i hi
  have hr := lift_red hp ha hd i
  exact ⟨_,_,track_red hB hr,track_red hW hr,
    fun j hj => by rw [hs'.stable E (show j ≤ i by omega),← hs'.stable E hj.le]; exact hz j hj,
    by rwa [hs'.stable E hi],by rwa [coeff_zero_eq_eval_zero,track_zero,hs'.center]⟩

theorem reduce_border (hp : RedPlane O P U) : RedPoly O (border P) (border U) := by
  apply RedPoly.of_coeff
  intro j
  rw [border_coeff,border_coeff]
  exact hp.coeff 0 j

theorem late [IsAlgClosed K] {W : Plane K} {D E M T Z : Plane (ResidueField O)}
    {α : ResidueField O} (hp : RedPlane O P U) (ha : Red O a α)
    (hr : (border P).eval a = 0) (hu : (derivative (border U)).eval α ≠ 0)
    (hA : RedPlane O A D) (hB : RedPlane O B E) (hW : RedPlane O W M)
    (hc : c ≠ 0) (hunit : (border M).eval α ≠ 0)
    (he : P ∣ A*B-MvPolynomial.C c*(x K^n*W)) (hm : n < k)
    (hz : x (ResidueField O)^(k+1) ∣ E-(U*T+x (ResidueField O)^k*Z)) :
    (border Z).eval α = 0 := by
  have hv := ((reduce_border hp).deriv.eval ha)
  have hd := hv.inv hu
  have hs : Simple P a ((derivative (border P)).eval a)⁻¹ := ⟨hr,inv_mul_cancel₀ (hv.ne hu)⟩
  have hs' : Simple U α ((derivative (border U)).eval α)⁻¹ :=
    ⟨((reduce_border hp).eval ha).eq (Red.zero O) hr,inv_mul_cancel₀ hu⟩
  let p := lift U α ((derivative (border U)).eval α)⁻¹ k
  have ht : X^(k+1) ∣ track p E-X^k*track p Z := by
    have h₀ := map_dvd (track p) hz
    rw [map_pow,track_x,map_sub,map_add,map_mul,map_mul,map_pow,track_x] at h₀
    convert dvd_add h₀ (dvd_mul_of_dvd_left (hs'.close k) (track p T)) using 1
    unfold p
    ring
  have ht' (j : ℕ) (hj : j ≤ k) :
      (track p E).coeff j = if k ≤ j then (track p Z).coeff (j-k) else 0 := by
    rw [← coeff_X_pow_mul',← sub_eq_zero,← coeff_sub]
    exact X_pow_dvd_iff.mp ht _ (by omega)
  by_contra hn
  apply factor hs hp ha hd hs' hA hB hW hc hunit he hm
  · exact fun j hj => (ht' j hj.le).trans (ite_eq_right hj.not_ge)
  change (track p E).coeff k ≠ 0
  rw [ht' k le_rfl,ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero,track_zero,
    show p.eval 0 = _ from hs'.center k]
  exact hn

end J2.Critical
