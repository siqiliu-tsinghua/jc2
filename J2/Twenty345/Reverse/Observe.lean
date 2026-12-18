module

public import J2.Twenty345.Sixth
public import J2.Minors.Allocation
public import J2.Minors.Tilt
public import J2.Poles.DoubleBox
public import J2.Poles.Translate

/-! # The sixth determinant at every exterior slope -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem shift (h : Input P Q R f J) (hl : 0 < l) (hu : l ≤ 6) (z : K) :
    Input (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q)
      (subst (x K) (shiftY l z) R) f J :=
  ⟨h.toData.shear hl hu z,h.zero,h.upper,h.law,h.lower⟩

omit [CharZero K] [IsAlgClosed K] in
theorem vertex (h : Input P Q R f J) : idx 0 40 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.first,show 40 = (f^2).natDegree by
    rw [natDegree_pow,h.degree],coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero 2 h.monic.ne_zero)

theorem observe (h : Input P Q R f J) (hp : Level (dir r l) P 40)
    (he : a+l = r*6) (hr : 0 < r) (hu : a*40 ≤ r*230) (N : ℕ) :
    let U := reindex (dir r l) (40*(l:ℤ)) 1 P
    let V := zoom a r (invert 6 60 Q)
    Source U V (r*230-a*40) (r*345) (r*2-a) ∧
    ∃ i M, Minors.Table U V U 40 N 5 M ∧ r*897+6*(a*39) = i+a*30 ∧
      (principalDet M 6).coeff i ≠ 0 := by
  intro U V
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 230 345 2 :=
    h.table.source h.source (by decide) (by decide) (by decide)
  obtain ⟨hw,hv⟩ := Residue.tilt h.table.first hp he
  have hs' := hs.change (by decide) hu hw
  rw [hv] at hs'
  choose T ht using MomentOrder.moment_table h.table (by decide) (by decide)
  obtain ⟨b,hb,hh⟩ := h.sixth ht
  have hx : (principalDet (forward T 40) 6).coeff 39 ≠ 0 := by
    rwa [hh,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hi (j : Fin 6) : j.val ≤ 5 := by omega
  have ha : (∑ i : Fin 6, i.val)+(∑ i : Fin 6, i.val) = 30 := principal_indices 5
  obtain ⟨i,M,t,hi,hn⟩ := Minors.outside h.table ht (k := 126) (by decide) hp he hr hi hi
    (i := 39) (j := 897) (by rw [ha]) hx N
  rw [ha] at hi
  exact ⟨hs',_,_,t,hi,hn⟩

theorem blocks (h : Input P Q R f J) (hp : Level (dir r l) P 40) (hr : 0 < r)
    (hs : r < 4*l) (hl : l ≤ r*6) (z : K) :
    20 ∣ (faceCol (dir r l) (40*(l:ℤ)) P).rootMultiplicity z := by
  let a := r*6-l
  have he : a+l = r*6 := by unfold a;omega
  have hu : a*40 < r*230 := by omega
  let N := r*897+6*(a*39)+17*(r*230-a*40)+1
  obtain ⟨ht,i,M,t,hi,hn⟩ := observe h hp he hr hu.le N
  have hw (j : Fin 6) : j.val ≤ 5 := by omega
  have ha := t.allocation (MomentOrder.ratio_of_source ht) (by omega)
    (by unfold N; omega) hw hw hn (by omega) (by omega) z
  change Bound (dir r l) P (40*(l:ℤ)) at hp
  rw [hp.border_reindex] at ha
  change 40 ∣ 6*(faceCol (dir r l) (40*(l:ℤ)) P).rootMultiplicity z at ha
  omega

theorem orders (h : Input P Q R f J) (hx : 0 < w 0) (hy : w 0 < 4*w 1)
    (hu : w 1 ≤ 6*w 0) (hp : Level w P 40) (z : K) :
    20 ∣ (faceCol w (40*w 1) P).rootMultiplicity z := by
  have hv : w = dir (w 0).toNat (w 1).toNat := by
    funext j
    fin_cases j <;> simp <;> omega
  have hb := blocks h (r := (w 0).toNat) (l := (w 1).toNat) (by rwa [← hv])
    (by omega) (by omega) (by omega) z
  rw [← hv,Int.toNat_of_nonneg (by omega : 0 ≤ w 1)] at hb
  exact hb

end J2.Twenty345.Reverse
