module

public import J2.Orbit363.Delay

/-! # Contact of the second reverse chart -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



def moved (t δ : K) (P : Plane K) := subst (x K) (shiftY 2 δ) (center t P)

structure Children (P : Plane K) (m : ℕ) : Prop where
  degree : (border P).natDegree = 22*m
  orders : ∀ t : K, 22 ∣ (border P).rootMultiplicity t
  reach : ∀ t r, 0 < r → (border P).rootMultiplicity t = r →
    ∃ l e : ℕ, ∃ δ : K, l*e = 4 ∧ r = 22*e ∧
      Bound (inward l 1) (moved t δ P) (-88)

variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

theorem children (hz : (border (back P)).rootMultiplicity z = 22*d)
    (hd : d = 1 ∨ d = 2) (hn : k*d = 4) :
    Children (focus k 1 (22*d) (center z (back P))) d := by
  let U := focus k 1 (22*d) (center z (back P))
  have hm : 0 < 22*d := by omega
  have hn' : k*(22*d) = 88 := by rw [mul_left_comm,hn]; decide
  have hk : 0 < k := Nat.pos_of_mul_pos_right (show 0 < k*d by omega)
  have hw := h.first_width hz hm hn'
  have he : border U = col (front (center z (back P)) (22*d) k 1) := by
    unfold U
    rw [focus,Nat.cast_one,hw.border_reindex]
    rfl
  have h₁ : (border U).natDegree = 22*d := he ▸ (h.start hz).front_degree hk (by decide)
  have h₂ (t : K) : 22 ∣ (border U).rootMultiplicity t := by
    rw [he]
    exact h.first_orders hz hm hk (by decide : 0 < 1) hn'.le hw _
  refine ⟨h₁,h₂,?_⟩
  intro t r hr ht
  have hu : border U ≠ 0 := by intro h; rw [h,natDegree_zero] at h₁; omega
  have hs : Starts (center t U) r := row_center_starts hu ht
  have hv : ∀ u : K, confined (subst (x K) (shiftY 2 u) (center t U)) r :=
    h.confined_child hz hm hn' hr hs
  have hg : Grid U k 4 0 := by
    intro b hb
    obtain ⟨e,he,rfl⟩ := reindex_hit hb
    have hh := h.grid.center z _ he
    rw [idx_left,idx_right,Nat.cast_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hw _ he)),
      wt_inward,show (k:ℤ)*↑(22*d:ℕ) = 88 by exact_mod_cast hn']
    simp only [Nat.cast_zero,zero_mul,sub_zero] at hh
    omega
  have h₂' := h₂ t
  have hm' := order_le_degree (border U) t
  change (border U).rootMultiplicity t = r at ht
  have hcase : r = 22 ∨ (r = 44 ∧ d = 2) := by omega
  rcases hcase with rfl|⟨rfl,rfl⟩
  · have hg' : Grid U 0 2 0 := by
      have hk : k = 2 ∨ k = 4 := by rcases hd with rfl|rfl <;> omega
      intro e he
      have hh := hg _ he
      rcases hk with rfl|rfl <;> norm_num at hh ⊢ <;> omega
    obtain ⟨u,hw⟩ := bound22 hs hv (hg'.center t)
    exact ⟨4,1,u,rfl,rfl,hw⟩
  have hkt : k = 2 := by omega
  subst k
  have h₀ : t = 0 := by
    by_contra h'
    obtain ⟨a,ha,he⟩ := full_multiplicity hu h₁ ht
    have hn := coeff_second_power h' (by decide : 0 < 44) ha
    rw [← he,border_coeff] at hn
    have hh := hg _ (MvPolynomial.mem_support_iff.mpr hn)
    norm_num at hh
  subst t
  have hv₀ : confined U 44 := by simpa [center,shiftY] using hv 0
  have hs₀ : Starts U 44 := by simpa [center] using hs
  exact ⟨2,2,0,rfl,rfl,by simpa [U,moved,center,shiftY] using bound44 hs₀ hv₀ hg⟩

end Sheet

end J2.Orbit363
