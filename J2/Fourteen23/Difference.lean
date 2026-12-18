module

public import J2.Fourteen23.Angular

/-! # The source at index 46 excludes the resonant first variation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}
omit [CharZero K] [IsAlgClosed K] in
theorem even_start (h : Expansion 2 3 F) (U V : Plane K) :
    x K^2 ∣ F 2 U V-(V^2-U^3) := by
  induction h with
  | base => rw [sub_self]; exact dvd_zero _
  | @sub F u v k e hk _ c ih =>
    rw [sub_right_comm]
    exact dvd_sub ih (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ k*2)) _) _)

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_focus (h : Bound (inward 2 3) P (-((2:ℤ)*m))) :
    zoom 2 3 P = x K^(2*m)*focus 2 3 m P := by
  unfold focus
  rw [← Nat.cast_mul]
  exact zoom_eq (by push_cast; exact h)

omit [CharZero K] [IsAlgClosed K] in
theorem SourceRow.low (hs : SourceRow P Q) (ht : Tie P Q 2 3 14 2 3) (hi : i < 2) :
    (coeffX (angQ Q^2-angP P^3) i).natDegree ≤ 15 := by
  obtain ⟨F,hF,G,hg⟩ := hs
  have hp : zoom 2 3 P = x K^(28*2)*angP P := zoom_focus ht.first
  have hq : zoom 2 3 Q = x K^(28*3)*angQ Q := zoom_focus ht.second
  have he := hF.zoom (m := 28) (D := 10) (d := 2) rfl hp hq
  rw [hg,map_mul,map_pow,show zoom 2 3 (x K) = x K^3 by simp [zoom],← pow_mul] at he
  rw [← coeffX_eq (even_start hF _ _) hi]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,← entry_pad _ _ _ (28*(2*3)),← he,
    show i+28*(2*3) = i+30+3*46 by omega,entry_pad,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem Local.bounds (h : Local P Q f J) :
    let A := border (angP P)
    let B := border (angQ Q)
    let p := coeffX (angP P) 1
    let q := coeffX (angQ Q) 1
    (B^2-A^3).natDegree ≤ 15 ∧ (2*B*q-3*A^2*p).natDegree ≤ 15 := by
  intro A B p q
  have h₀ := h.src.low h.tied (by decide : 0 < 2)
  rw [coeffX_zero,map_sub,map_pow,map_pow] at h₀
  refine ⟨h₀,?_⟩
  have hh : coeffX (angQ Q^2-angP P^3) 1 = 2*B*q-3*A^2*p := by
    rw [sq,pow_succ _ 2,sq]
    simp only [coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [A,B,p,q]
    ring
  rw [← hh]
  exact h.src.low h.tied (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem short (ha : A.natDegree = 28) (hb : B.natDegree = 42) (hp : D.natDegree ≤ 28)
    (hl : (B^2-A^3).natDegree ≤ 15) (hd : (2*B*E-3*A^2*D).natDegree ≤ 15) :
    (6*B*D-4*A*E).natDegree ≤ 1 := by
  let W := 6*B*D-4*A*E
  have hv : (B*W).natDegree ≤ 43 := by
    rw [show B*W = 6*((B^2-A^3)*D)-2*(A*(2*B*E-3*A^2*D)) by unfold W; ring]
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · simpa only [map_ofNat] using (natDegree_C_mul_le (6:K) ((B^2-A^3)*D)).trans
        (natDegree_mul_le.trans (by omega : (B^2-A^3).natDegree+D.natDegree ≤ 43))
    simpa only [map_ofNat] using (natDegree_C_mul_le (2:K) (A*(2*B*E-3*A^2*D))).trans
      (natDegree_mul_le.trans (by omega : A.natDegree+(2*B*E-3*A^2*D).natDegree ≤ 43))
  change W.natDegree ≤ 1
  by_cases hw : W = 0
  · simp [hw]
  rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)) hw,hb] at hv
  omega

theorem Centered.bounds (h : Centered P Q R f J) :
    let A := border (angP P)
    let B := border (angQ Q)
    let p := coeffX (angP P) 1
    let q := coeffX (angQ Q) 1
    (B^2-A^3).natDegree ≤ 15 ∧ (2*B*q-3*A^2*p).natDegree ≤ 15 :=
  h.localData.bounds

end J2.Fourteen23
