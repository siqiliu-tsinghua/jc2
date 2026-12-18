module

public import J2.Split360.Joint

/-! # A simultaneous translation at infinity to depth six -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

theorem Joint.regular (t : Joint P Q) : RegularAt Q 60 6 := by
  suffices ∀ k : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Wide (front Q 60 a b) → b*k < a) →
      RegularAt Q 60 6 from this 0 (by simp; intros; assumption)
  intro k hv
  induction hu : 360-k using Nat.strong_induction_on generalizing Q P k with
  | h u ih =>
    have hs : Starts Q 60 := t.starts
    obtain ⟨a,b,ha,hb,hl,hw,hv'⟩ := slope hs (by decide) (by decide : 0 < 360)
    rcases hl.eq_or_lt with hdl|hlt
    · have hd := weaken (u := 6) (v := 1) hw hb (by omega)
      rw [Nat.cast_one,← Nat.cast_mul] at hd
      exact ⟨0,_,by simpa [zoom] using (zoom_eq (a := 6) (b := 1) hd)⟩
    obtain ⟨hco,hwide⟩ := hv' hlt
    have hs' : Split Q Q (front Q 60 a b) 1 1 60 a b :=
      ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,by simp⟩
    have hdeg := hs'.degree hb
    have hne : col (front Q 60 a b) ≠ 0 := fun h => by rw [h,natDegree_zero] at hdeg; omega
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (col (front Q 60 a b)) (by
      rw [Polynomial.degree_eq_natDegree hne,hdeg]; simp)
    have hu' := ((order_le_degree _ z).trans_eq hdeg).antisymm
      (Nat.le_of_dvd ((rootMultiplicity_pos hne).mpr hz) (t.divides ha hb hlt hw z))
    obtain rfl := hs'.integer hb hco (by decide) hu'
    have hc := hv a 1 ha hb hwide
    let U := subst (x K) (shiftY a z)
    have hw' : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Wide (front (U Q) 60 a' b') → b'*a < a' := by
      intro a' b' h₁ h₂ hw''
      obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
      exact hw''.after h₁ h₂ hb₀ (hh₀.symm ▸ hs'.translate hu')
    obtain ⟨p,hp⟩ := ih (360-a) (by omega) (t.move ha z) a hw' rfl
    refine ⟨p+C z*X^a,?_⟩
    simpa only [U,subst_subst,subst_x,shiftY,map_add,subst_y,subst_C,map_mul,map_pow,
      along_C,along_X,add_assoc] using hp



theorem Board.regular (h : Board P Q T b e u v J) :
    ∃ p : K[X], Light.Deep 6 270 (translateY p (atInfinity 270 P)) := by
  have hs := h.horizontal
  have hh : Bound (dir 1 1) P ↑(270:ℕ) := total_bound hs.data.left
  have hg : Bound (dir 1 1) Q ↑(360:ℕ) := total_bound hs.data.right
  obtain ⟨p,_,_,hp⟩ := common_infinity hs.minimal.keller.swap hg hh
    (hs.minimal.horizontal_right hs.right).bound h.rightOrders.1 (by rw [h.rightOrders.2.1])
    (by decide) (by decide) rfl h.joint.regular
  exact ⟨p,hp⟩

end J2.Split360
