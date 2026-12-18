module

public import J2.Wide378.Thirty.Moments
public import J2.Poles.DoubleBox
public import J2.Local.Diagonal

/-! # The extremal second determinant on the reverse faces

We use an outer table of slope four to include every direction needed
for the descent to slope one half. At the diagonal the multiplicity
of each root is divisible by 36. Each block of 36 retains one full step. -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Poles TwoRows

variable {K : Type*} [Field K] {P Q R : Plane K} {f : K[X]} {a b z J : K}
    {r s u n : ℕ}

structure Reverse (P Q R : Plane K) (f : K[X]) (a J : K) : Prop where
  full : Data 2 3 18 2 36 4 P Q R f J
  root : f.rootMultiplicity a = 30
  high : Level (dir 1 1) P 72
  hit : Hit P Q 72 38

private theorem four (hp : Level (dir 1 1) P n) : Level (dir 1 4) P n := by
  intro d hd
  have := hp d hd
  rw [wt_dir,dir_one] at this ⊢
  omega

theorem Frame.reverse [CharZero K] [IsAlgClosed K] (h : Frame P Q f a J) :
    ∃ R, Reverse P Q R f a J := by
  obtain ⟨_,_,t,_⟩ := h.moments
  obtain ⟨R,hr⟩ := table t.monic (by decide) (γ := 4) (by decide)
    (four h.leftHigh) (n := 108) (four h.rightHigh)
  exact ⟨R,h.withTable hr,h.root,h.leftHigh,h.hit⟩

namespace Reverse
variable (h : Reverse P Q R f a J)
include h

theorem shift (b : K) : Reverse (tilt b P) (tilt b Q) (tilt b R) f a J :=
  ⟨h.full.shear (by decide) (by decide) b,h.root,h.high.tilt (by decide) b,
    h.hit.shear (by decide) 1 b⟩

theorem observe (hp : Level (dir r s) P 72) (he : u+s = r*4)
    (hr : 0 < r) (hu : u*72 ≤ r*252) (N : ℕ) :
    let U := reindex (dir r s) (72*(s:ℤ)) 1 P
    let V := zoom u r (invert 4 108 Q)
    Source U V (r*252-u*72) (r*378) (r*2-u) ∧
    ∃ i M, Minors.Table U V U 72 N 1 M ∧ r*266+2*(u*71) = i+2*u ∧
      (Minors.block M (Fin.val : Fin 2 → ℕ) Fin.val).det.coeff i ≠ 0 := by
  have hs : Source (invert 4 72 P) (invert 4 108 Q) 252 378 2 :=
    h.full.table.source h.full.source (by decide) (by decide) (by decide)
  exact h.hit.level h.full.table (by decide) (by decide) hs (by decide)
    (k := 148) (by decide) (j := 266) rfl hp he hr hu N

variable [CharZero K] [IsAlgClosed K]

theorem blocks (hp : Level (dir r s) P 72) (hr : 0 < r)
    (hs : r < 2*s) (hl : s < r*4) (z : K) :
    36 ∣ (faceCol (dir r s) (72*(s:ℤ)) P).rootMultiplicity z := by
  let u := r*4-s
  have he : u+s = r*4 := by unfold u; omega
  have hu : u*72 < r*252 := by omega
  let N := r*266+2*(u*71)+5*(r*252-u*72)+1
  obtain ⟨ht,i,M,t,hi,hn⟩ := h.observe hp he hr hu.le N
  have hw (j : Fin 2) : j.val ≤ 1 := by omega
  have hv := t.allocation (MomentOrder.ratio_of_source ht) (by omega)
    (by unfold N; omega) hw hw hn (by omega) (by omega) z
  change Bound (dir r s) P (72*(s:ℤ)) at hp
  rw [hp.border_reindex] at hv
  exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide) hv

theorem orders : LevelOrders P 72 36 := by
  refine ⟨by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.full.first,show 72 = (f^2).natDegree by
      rw [natDegree_pow,h.full.degree],coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (pow_ne_zero 2 h.full.monic.ne_zero)
  intro v hx hy hd hl hp z
  have hv : v = dir (v 0).toNat (v 1).toNat := by
    funext j
    fin_cases j <;> simp <;> omega
  have hb := h.blocks (r := (v 0).toNat) (s := (v 1).toNat) (by rwa [← hv])
    (by omega) (by omega) (by omega) z
  rw [← hv,Int.toNat_of_nonneg hy.le] at hb
  exact hb

theorem half_width (hz : (faceCol (dir 1 1) 72 P).rootMultiplicity z = 36) :
    Bound (axis 0) (tilt z P) 36 := by
  obtain ⟨hs,i,M,t,hi,hn⟩ := h.observe (r := 1) (s := 1) h.high (u := 3) rfl
    (by decide) (by decide) 900
  have he : i = 686 := by omega
  subst i
  apply TwoRows.width h.high
  apply TwoRows.half (E := 36) t (by decide) _ hs (by decide) (by decide) (by decide) hn
  have hp : Bound (dir 1 1) P 72 := h.high
  change (border (reindex (dir 1 1) 72 1 P)).rootMultiplicity z = 36
  rwa [hp.border_reindex]

theorem alternatives :
    let L := faceCol (dir 1 1) 72 P
    (∃ b : K, L.rootMultiplicity b = 72) ∨
    ∃ b c : K, c ≠ b ∧ L.rootMultiplicity b = 36 ∧ L.rootMultiplicity c = 36 := by
  apply two_blocks (by decide : 0 < 36)
  · simpa using h.high.faceCol_degree h.orders.vertex (by decide) (by decide)
  exact h.blocks (r := 1) (s := 1) h.high (by decide) (by decide) (by decide)

end Reverse
end J2.Wide378.Thirty
