module

public import J2.SevenOrbit.Positive
public import J2.Transfer.Turn
public import J2.Univariate.Orders

/-! # Only multiples of eight can occur in the first 32 rows of a small bracket -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}

/-- The two leading rows at the heavy root, before any correction. -/
structure Rows (P : Plane K) (f : Polynomial K) : Prop where
  base : Layer 0 1 16 P 16 (f^2)
  order : (f^2).rootMultiplicity 0 = 56
  focus : ∃ (G : Polynomial K) (u : K), Layer 1 4 16 P 8 G ∧
    G.natDegree = 56 ∧ G.rootMultiplicity u = 14

/-- Both bounds are preserved by the corrections in the three possible rows. -/
structure Small (P R : Plane K) : Prop where
  base : Bound (inward 0 1) (localJac 16 48 P R) (-39)
  focus : Bound (inward 1 4) (localJac 16 48 P R) (-240)

theorem Small.sub (h : Small P R) (k : Small P S) (a : K) :
    Small P (R - MvPolynomial.C a * S) := by
  constructor <;> rw [localJac_sub,localJac_C_mul]
  · exact h.base.sub (k.base.C_mul a)
  · exact h.focus.sub (k.focus.C_mul a)

variable [CharZero K]

theorem Rows.period (h : Rows P f) (s : Small P R)
    (hr : Layer 0 1 48 R A g) (ha : 16 < A) : RowRel 16 A (f^2) g ∧ 8 ∣ A := by
  have he := h.base.bracket hr
  rw [s.base.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at he
  have ht : RowRel 16 A (f^2) g := he
  have hd : 0 < (f^2).natDegree := by
    have := order_le_degree (f^2) 0
    rw [h.order] at this
    omega
  have hl := ht.orders (by decide) (h.base.ne (by decide)) (hr.ne (by decide)) hd 0
  rw [h.order] at hl
  obtain ⟨G,u,hG,hD,hU⟩ := h.focus
  obtain ⟨B,F,hF⟩ := layer_exists 1 4 48 hr.top.nonzero
  obtain ⟨hl₁,hl₂⟩ := hr.turn hF (by decide) (by decide) (by decide)
  have hb : 8 < B := by omega
  have hm := hG.bracket hF
  rw [s.focus.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at hm
  have hh : RowRel 8 B G F := hm
  have hn := hG.ne (by decide)
  have hn' := hF.ne (by decide)
  have hg : 0 < G.natDegree := by omega
  have ht' := hh.degrees (by decide) hn hn' hg
  have ht'' := hh.orders (by decide) hn hn' hg u
  rw [hD] at ht'
  rw [hU] at ht''
  exact ⟨ht,by omega⟩

theorem Rows.gap (h : Rows P f) (s : Small P R)
    (hn : 8 ∣ A) (hl : 24 ≤ A) (hb : Bound (inward 0 1) R (A-48-1)) :
    Bound (inward 0 1) R (A-48-8) := by
  by_cases hr : R = 0
  · rw [hr]; exact bound_zero _ _
  obtain ⟨B,g,hg⟩ := layer_exists 0 1 48 hr
  have hu := hg.top.le hb
  apply hg.top.bound.mono
  by_contra! hc
  have := (h.period s hg (by omega)).2
  omega

theorem Rows.step (h : Rows P f) (s : Small P R)
    (hn : 8 ∣ A) (hl : 24 ≤ A) (hb : Bound (inward 0 1) R (A-48))
    (hs : Layer 0 1 48 S A (f^k)) (ha : k*8 = A) (ht : Small P S) :
    ∃ a : K, Small P (R - MvPolynomial.C a * S) ∧
      Bound (inward 0 1) (R - MvPolynomial.C a * S) (A-48-8) := by
  by_cases he : face (inward 0 1) (A-48) R = 0
  · refine ⟨0,s.sub ht _,?_⟩
    rw [map_zero,zero_mul,sub_zero]
    exact h.gap s hn hl (hb.drop he)
  have hr : Layer 0 1 48 R A (faceCol (inward 0 1) (A-48) R) := by
    constructor <;> rw [one_mul]
    · exact ⟨hb,he⟩
    · rfl
  have hm := (h.period s hr (by omega)).1
  have hk : RowRel 16 A (f^2) (f^k) := by
    have h₀ : RowRel 16 8 (f^2) f := by
      simp only [RowRel,derivative_pow]
      push_cast
      rw [map_ofNat]
      ring
    rw [← ha]
    exact h₀.pow k
  obtain ⟨a,hnz,hg⟩ := hm.unique hk (by decide) (h.base.ne (by decide))
    (hr.ne (by decide)) (hs.ne (by decide))
  rw [hg] at hr
  have hd := hr.drop (hs.C_mul hnz) (by decide)
  rw [one_mul] at hd
  exact ⟨a,s.sub ht _,h.gap (s.sub ht _) hn hl hd⟩

end J2.SevenOrbit
