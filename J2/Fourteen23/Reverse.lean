module

public import J2.Fourteen23.Index
public import J2.TwoRows.Exterior
public import J2.Poles.DoubleBox

/-! # The second determinant forces blocks of twenty on every relevant face -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue ThreeSixes TwoRows

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H G : Plane K}
    {f : K[X]} {J z d : K} {i w n : ℕ}
variable {r s l u : ℕ}

structure Reverse (P Q R : Plane K) (f : K[X]) (J : K) : Prop where
  full : Full P Q R f J
  hit : Hit P Q 40 22

namespace Reverse
variable (h : Reverse P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem observe (hp : Level (dir r s) P 40) (he : u+s = r*6)
    (hr : 0 < r) (hu : u*40 ≤ r*220) (N : ℕ) :
    let U := reindex (dir r s) (40*(s:ℤ)) 1 P
    let V := zoom u r (invert 6 60 Q)
    Source U V (r*220-u*40) (r*330) (r*2-u) ∧
    ∃ i M, Minors.Table U V U 40 N 1 M ∧ r*242+2*(u*39) = i+2*u ∧
      (Minors.block M (Fin.val : Fin 2 → ℕ) Fin.val).det.coeff i ≠ 0 := by
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 220 330 2 :=
    h.full.table.source h.full.source (by decide) (by decide) (by decide)
  exact h.hit.level h.full.table (by decide) (by decide) hs (by decide)
    (k := 126) (by decide) (j := 242) rfl hp he hr hu N

theorem blocks (hp : Level (dir r s) P 40) (hr : 0 < r)
    (hs : r < 2*s) (hl : s < r*4) (a : K) :
    20 ∣ (faceCol (dir r s) (40*(s:ℤ)) P).rootMultiplicity a := by
  let u := r*6-s
  have he : u+s = r*6 := by unfold u; omega
  have hu : u*40 < r*220 := by omega
  let N := r*242+2*(u*39)+5*(r*220-u*40)+1
  obtain ⟨ht,i,M,t,hi,hn⟩ := h.observe hp he hr hu.le N
  have hw (j : Fin 2) : j.val ≤ 1 := by omega
  have ha := t.allocation (MomentOrder.ratio_of_source ht) (by omega)
    (by unfold N; omega) hw hw hn (by omega) (by omega) a
  change Bound (dir r s) P (40*(s:ℤ)) at hp
  rw [hp.border_reindex] at ha
  change 40 ∣ 2*(faceCol (dir r s) (40*(s:ℤ)) P).rootMultiplicity a at ha
  omega

theorem orders : LevelOrders P 40 20 := by
  refine ⟨by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.full.first,show 40 = (f^2).natDegree by
      rw [natDegree_pow,h.full.degree],coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (pow_ne_zero 2 h.full.monic.ne_zero)
  intro v hx hy hd hl hp a
  have hv : v = dir (v 0).toNat (v 1).toNat := by
    funext j
    fin_cases j <;> simp <;> omega
  have hb := h.blocks (r := (v 0).toNat) (s := (v 1).toNat) (by rwa [← hv])
    (by omega) (by omega) (by omega) a
  rw [← hv,Int.toNat_of_nonneg hy.le] at hb
  exact hb

theorem half_width (hp : Level (dir 1 1) P 40)
    (hz : (faceCol (dir 1 1) 40 P).rootMultiplicity z = 20) :
    Bound (axis 0) (tilt z P) 20 := by
  obtain ⟨hs,i,M,t,hi,hn⟩ := h.observe (r := 1) (s := 1) hp (u := 5) rfl
    (by decide) (by decide) 1000
  have he : i = 622 := by omega
  subst i
  apply TwoRows.width hp
  apply TwoRows.half (E := 20) t (by decide) _ hs (by decide) (by decide) (by decide) hn
  change Bound (dir 1 1) P 40 at hp
  change (border (reindex (dir 1 1) 40 1 P)).rootMultiplicity z = 20
  rw [hp.border_reindex]
  exact hz

end Reverse

end J2.Fourteen23
