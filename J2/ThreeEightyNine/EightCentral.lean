module

public import J2.ThreeEightyNine.EightCapacity
import J2.Poles.NextDiagonal
import J2.Poles.OuterFacePole
import J2.Poles.Spacing

/-! # The next edge at the central root of a twofold split -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

omit [CharZero K] [IsAlgClosed K] in
private theorem five_gaps {v : Weight} {L : ℤ} (hy : 0 < v 1)
    (hx : 2*v 1 < v 0) (hu : v 0 < 3*v 1) : Gaps 5 (faceCol v L P) := by
  intro i j hi hj hij
  have h₀ := between (p := 2) hy (by simpa) (by simpa using hu) (by decide) hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have hp : 0 < v 0 := by omega
  have h₃ : (t 0:ℤ)+1 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hu + mul_le_mul_of_nonneg_right
      (show (i:ℤ)+3 ≤ j by omega) hy.le) hp.le
  have h₄ : (i:ℤ)+4 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 2*hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+2 ≤ d 0 by omega) hp.le) hy.le
  omega

private theorem next_slope (g : Three P Q R T f J 2 n)
    {v : Weight} {L : ℤ} {k l : ℕ} (he : 2*l+k = 66) (hl : 18 ≤ l)
    (hy : 0 < v 1) (hx : 2*v 1 < v 0) (hL : L = v 0*l+v 1*k)
    (ht : Top v P L) (hd : (faceCol v L P).natDegree = k)
    (ho : (faceCol v L P).rootMultiplicity 0 < k) : 3*v 1 ≤ v 0 := by
  by_contra! hu
  have hp : 0 < v 0 := by omega
  have hf := ht.faceCol_ne hp.ne'
  have hg : Gaps 5 (faceCol v L P) := five_gaps hy hx hu
  have hm : 54*v 1 < L-v 0*6 := by
    have h : (2:ℤ)*l+k = 66 := by exact_mod_cast he
    linear_combination hL.symm + v 1*h.symm + 12*hx +
      mul_le_mul_of_nonneg_left (show (18:ℤ) ≤ l by omega) (sub_nonneg.mpr hx.le)
  have hL' : v 0*(6:ℤ) < L := by omega
  obtain ⟨x,hn,hr,_⟩ := hg.order_at_zero hf (by omega)
  have hdv := g.toBoard.orders.2.orders hy hp.ne' hL' ht x
  have hzero : (faceCol v L P).rootMultiplicity 0 = 0 := by
    have := hg.mass hf hn
    omega
  obtain ⟨z,hz,hdiv⟩ := outer_face_pole (c := 2) g.equation g.jn rfl hp
    (by norm_num; omega) hL' ht (by omega) (by
      intro z
      by_cases heq : z = 0
      · subst z; omega
      have := hg.order_bound heq
      omega)
  have hz' : z ≠ 0 := by intro e; subst z; omega
  have h₁ := hg.order_bound hz'
  have h₂ := g.toBoard.orders.2.orders hy hp.ne' hL' ht z
  rw [show (faceCol v L P).rootMultiplicity z = 6 by omega] at hdiv
  norm_num at hdiv
  have := Int.le_of_dvd (by omega) hdiv
  omega

theorem central (g : Three P Q R T f J 2 n) :
    Bound (dir 3 1) P (66+6*(n:ℤ)) := by
  have hl : 18 ≤ 6*n := by have := g.remaining; omega
  have hz := g.split.order
  let k := (faceCol (dir 2 1) 66 P).rootMultiplicity 0
  have he : 2*(6*n)+k = 66 := by
    change k + 6*(2*n) = 66 at hz
    omega
  have hs : Bound (dir 2 1) P 66 := by simpa [Level] using g.split.level
  intro d hd
  have hh := hs _ hd
  rw [wt_dir] at hh ⊢
  by_cases hb : Bound (axis 0) P ↑(6*n)
  · have := hb _ hd
    rw [wt_axis] at this
    omega
  have ht₀ : Top (dir 2 1) P 66 :=
    top_of_mem hs g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨v,L,hy,hx,hL,ht,hdeg,ho⟩ :=
    next_from_integral (m := 66) (n := 2) (k := k) (by decide) ht₀ rfl
      (l := 6*n) (by omega) hb
  have hv := g.next_slope he hl hy (by simpa using hx) hL ht hdeg ho
  have hh' := ht.1 _ hd
  rw [wt_pair,hL] at hh'
  by_cases hd' : (d 0:ℤ) ≤ (↑(6*n):ℤ)
  · omega
  have he' : 2*(↑(6*n):ℤ)+k = 66 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ hy
  push_cast at *
  linear_combination hh' + v 1*he' + mul_le_mul_of_nonneg_right hv
    (sub_nonneg.mpr (le_of_not_ge hd'))

theorem inward_three (g : Three P Q R T f J 2 3) :
    Bound (inward 1 3) (reindex (dir 2 1) 66 1 P) (-30) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have hu := g.central _ hv
  have hw : wt (dir 2 1) v ≤ 66 := by simpa using g.split.level _ hv
  rw [wt_dir] at hu
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hw),wt_dir]
  omega

end Three

end J2.ThreeEightyNine.Eights
