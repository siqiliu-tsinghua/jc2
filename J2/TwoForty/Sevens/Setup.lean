module

public import J2.TwoForty.Sevens.Single
public import J2.TwoTwentyEight.Pole
public import J2.Transfer.Branch
public import J2.Path.Horizontal
public import J2.Light.Turn

/-! # Normalization of the double seven at the extra horizontal factor -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Sevens
open Polynomial Poles Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H Z : Plane K}
    {f W M D E U V N : Polynomial K} {J z b : K}

/-- The complementary horizontal factor has just one root. -/
structure Capped (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    TwoTwentyEight.Sevens P Q f J where
  hp : Bound (axis 1) P 32
  hq : Bound (axis 1) Q 48
  leftCap : Bound (axis 0) P 8
  rightCap : Bound (axis 0) Q 12
  full : ∃ t : K, t ≠ 0 ∧ (slice P 32).rootMultiplicity t = 8

theorem reduced (h : Base P Q f W J)
    (hp : CornerBound (dir 1 (↑(4+1:ℕ))) P 8 32)
    (ho : ∃ t : K, t ≠ 0 ∧ (slice P 32).rootMultiplicity t = 8)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7) :
    ∃ (U V : Plane K) (F : Polynomial K) (L : K), Capped U V F L := by
  by_cases hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact (single h hl hp).elim
  push Not at hl
  obtain ⟨a,ha,hm⟩ := hl
  have h₁ := (hs a).resolve_left (by omega)
  obtain ⟨R,L,d⟩ := h.rescale ha
  let F := scaled a 16 f
  have hd : F.rootMultiplicity 1 = 7 := by
    rw [show F = scaled a 16 f from rfl,scaled_order_at ha h.monic.ne_zero,mul_one,h₁]
  have hl : ∀ t : K, t ≠ 0 → t ≠ 1 → F.rootMultiplicity t ≤ 1 := by
    intro t ht hu
    rw [show F = scaled a 16 f from rfl,scaled_order_at ha h.monic.ne_zero]
    obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
    rw [h.root,map_zero,sub_zero] at hg
    have hg' : g ≠ 0 := by intro he; exact hn (by simp [he])
    have he := h.deg
    rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg',natDegree_X_pow] at he
    have hq : ∀ b : K, b ≠ 0 → f.rootMultiplicity b = g.rootMultiplicity b := by
      intro b hb
      rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg'),
        rootMultiplicity_eq_zero (by simp [IsRoot,hb]),zero_add]
    have ht' := hq _ (mul_ne_zero ha ht)
    have hb := Cover.two_orders hg' (show a*t ≠ a by simpa [ha] using hu)
    have hh := hs (a*t)
    rw [hq a ha] at h₁
    omega
  have localPair {A B : Plane K} (s : Base A B F R L) :
      TwoTwentyEight.Sevens A B F L :=
    ⟨⟨by decide,by decide,by decide,by decide,s.bound,s.monic,s.deg,s.clock,s.first,s.second,
      s.jn,s.equation⟩,s.root,hd,hl⟩
  have hn := (localPair d).pole d.poly
  obtain ⟨U,V,g,hu,he⟩ := d.lower_preserve hn (by decide) (hp.dilate _ _ _)
  have hv := g.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hu
  refine ⟨U,V,F,L,localPair g,g.poly.height,g.secondHeight,hu,hv,?_⟩
  change ∃ t : K, t ≠ 0 ∧ (slice U (2*16)).rootMultiplicity t = 8
  rwa [he,fixed_slice P ha]

theorem setup (h : Branch P Q H z 80 2 3 60 16 4 1 4 3 7) (w : Normal P Q 2 3 64 16) :
    ∃ (U V : Plane K) (F : Polynomial K) (L : K), Capped U V F L := by
  obtain ⟨U,V,f,W,J,g,hp,ho,hr⟩ := principal_with_orders h w rfl (n := 8) rfl (.inl (by decide))
  apply reduced g hp
  · have hh := g.poly.nonzero
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (slice U (2*16))
      (degree_ne_of_natDegree_ne (n := 0) (by rw [g.top]; decide))
    have ht' : t ≠ 0 := by
      intro he'
      rw [IsRoot,he',g.poly.origin] at ht
      exact one_ne_zero ht
    refine ⟨t,ht',?_⟩
    have h₁ := (rootMultiplicity_pos hh).mpr ht
    have h₂ := (order_le_degree (slice U (2*16)) t).trans_eq g.top
    obtain ⟨T,hT⟩ := w.horizontal_data
    obtain ⟨α,_,ha,_,hf,_⟩ := hT.powers
    have h₃ := h.step_root (w.minimal.horizontal w.left) ha hf hT.ne t
    have h₄ := hr t ht'
    change (slice U (2*16)).rootMultiplicity t = (row (stripe P (2*16))).rootMultiplicity t at h₄
    rw [hf,map_mul,row_C,map_pow,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
      (pow_ne_zero _ hT.ne)),rootMultiplicity_C,order_pow hT.ne] at h₄
    change (slice U (2*16)).rootMultiplicity t = 8
    omega
  suffices hl : ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 by
    intro t
    rw [ho]
    simpa only [GD.unit_order h.col_ne] using hl (t+z^4)
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 60 16 4 1 4 3 7).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

theorem Capped.width (h : Capped P Q f J) :
    ∃ G, Light.Deep 3 24 (move G (Moment.turn 8 32 P)) := by
  have hp : Box P 8 32 := ⟨h.leftCap,h.hp⟩
  have hq : Box Q 12 48 := ⟨h.rightCap,h.hq⟩
  obtain ⟨t,ht,ho⟩ := h.full
  have hd : (slice P 32).natDegree = 8 := by
    refine le_antisymm ?_ (ho ▸ order_le_degree _ _)
    exact h.leftCap.slice_degree (by decide)
  have hr : (border (Moment.turn 8 32 P)).rootMultiplicity t⁻¹ = 8 := by
    rw [hp.border_reverse hd,order_reverse _ ht,ho]
  have hv := row_center_starts (show border (Moment.turn 8 32 P) ≠ 0 by
    intro hh; rw [hh,rootMultiplicity_zero] at hr; omega) hr
  have ht' : localJac (↑(32:ℕ)) (↑(48:ℕ)) (center t⁻¹ (Moment.turn 8 32 P)) (center t⁻¹ (Moment.turn 12 48 Q)) =
      x K^(32+48-1:ℕ)*(MvPolynomial.C (-J)*(y K+MvPolynomial.C t⁻¹)^2) := by
    rw [center,localJac_subst_y,hp.turn_eqn hq h.equation (j := 2) (by decide),← Nat.cast_add (R := ℤ),
      ← Nat.cast_one (R := ℤ),← Nat.cast_sub (by omega : 1 ≤ (32:ℕ)+48),Int.toNat_natCast]
    simp [y,mul_left_comm,mul_comm]
  obtain ⟨U,path,_,hb⟩ := GD.unit_until (E := 32) (F := 48) (c := 1) hv (by decide)
    (by decide) ht' (by simp [h.jn,ht]) (by decide : 24 ≤ 32) (by decide +kernel)
  obtain ⟨p,_,rfl⟩ := Light.arc path
  refine ⟨-p,?_⟩
  rw [Moment.move,moveY,map_neg,sub_neg_eq_add]
  intro d hd
  have := hb d hd
  rw [wt_inward] at this ⊢
  omega

end J2.TwoForty.Sevens
