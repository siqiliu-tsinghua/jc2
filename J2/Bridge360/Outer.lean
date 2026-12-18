module

public import J2.Bridge360.Minors
public import J2.Bridge360.Readings
public import J2.Poles.Forced

/-! # Conservation of residues at the two roots of the upper side -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V B R W H T G : Plane K} {z b v J : K} {f F : K[X]} {i j m k : ℕ} {M : ℕ → ℕ → K}
variable {a : K} {A : ℕ → K[X]}

def Pair (U : Plane K) (a b : K) :=
  border U = C a*((X-C 0)^48*(X-C b)^12)

omit [CharZero K] [IsAlgClosed K] in
theorem pair (h : Gap 30 1 24 30 3 U V P Q) (hb : b ≠ 0)
    (hw : (border U).rootMultiplicity b = 12) : ∃ a, a ≠ 0 ∧ Pair U a b := by
  have hn := leadingCoeff_ne_zero.mpr h.nonzero
  have he := two_roots (GD.unit_monic h.nonzero) hb
    (a := 48) (b := 12) (by rw [GD.unit_degree h.nonzero]; exact h.degree)
    (by rw [GD.unit_order h.nonzero]; exact h.order)
    (by rw [GD.unit_order h.nonzero]; exact hw)
  refine ⟨_,hn,?_⟩
  unfold Pair
  rw [map_zero,sub_zero,← he,GD.unitLeading,mul_left_comm,← map_mul,mul_inv_cancel₀ hn,
    map_one,mul_one]

omit [CharZero K] [IsAlgClosed K] in
theorem outer (h : Gap 30 1 24 30 3 U V P Q) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : Pair U a b) : ∃ (B : Plane K) (A : ℕ → K[X]), border B = (X-C b)^12 ∧
      ∀ j : ℕ, Hankel.Read U (y K^j*V) B 12 2000 (A j) := by
  obtain ⟨D,R,hR,_⟩ := above_level h.left h.right h.nonzero h.degree (by decide)
    (by decide) (N := 2000) (i := 32) (by decide)
  have h₁ := (monic_X_sub_C (0:K)).pow 48
  have h₂ := (monic_X_sub_C b).pow 12
  have he := hR.border_of_degree (by decide) (h₁.mul h₂)
    (by rw [h₁.natDegree_mul h₂]; simp) ha e
  have hc := coprime_linear (z := (0:K)) (v := X-C b) (by simp [hb])
  obtain ⟨_,B,_,_,_,p,_,he',_⟩ := hR.split (k := 48) (l := 12)
    (by decide) (by decide) h₁ (by simp) h₂ (by simp) he hc.pow (by decide : 0 < 2000)
  choose W hw using fun j : ℕ => p.multiply (by decide) (y K^j)
  exact ⟨B,fun j => slice (W j) 11,he',fun j => ⟨W j,hw j,rfl⟩⟩

omit [CharZero K] [IsAlgClosed K] in
theorem conserve (h : Gap 30 1 24 30 3 U V P Q) (t : Seventeen.Marked 24 P Q f J)
    (m : Samples P Q M) (ha : a ≠ 0) (hb : b ≠ 0) (e : Pair U a b)
    (he : border B = (X-C b)^12)
    (p : ∀ j : ℕ, Hankel.Read U (y K^j*V) B 12 2000 (A j))
    (hi : 7 ≤ i) (hu : i ≤ 9) (hj : j ≤ 12) :
    M i j + (A j).coeff (25+i+j) = 0 := by
  let k := 25+i+j
  have hv : Level (dir 1 1) (y K^j*V) (j+3*30) :=
    (((bound_y _ _).pow _).mul h.right).mono (by simp only [Nat.cast_add,add_mul,Nat.cast_one,le_refl])
  have hk : k < 2000 := by unfold k; omega
  have ht : AtIndex U (y K^j*V) (48+12) 2000 k 0 :=
    above_level h.left hv h.nonzero h.degree (by decide) (by decide) (by unfold k; omega)
  obtain ⟨w,u,hw,hu',hs⟩ := ht.split (by decide) (by decide) hk ha (Ne.symm hb) e
  have hw' : Value U (y K^j*V) 48 2000 k w := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw
  obtain ⟨hp,hP⟩ := read_at h.first
  obtain ⟨hq,hQ⟩ := read_at (SeventeenLink.product h.second j)
  have hg := hw'.next (by decide) (by decide) (by decide) hp hq
    (j := i) (by unfold k; omega) (M := 160) (by omega)
  rw [hP,hQ] at hg
  obtain ⟨R,hR,hr⟩ := p j
  have hu'' := hu'.unique (hR.centered (by decide) he k) hk
  rw [m.unique t (by omega) hg,← hr,slice_coeff]
  rw [hu''] at hs
  exact hs.symm

end J2.Bridge360
