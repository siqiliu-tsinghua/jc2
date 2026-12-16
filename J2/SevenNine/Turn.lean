module

public import J2.SevenNine.Column

/-! # Projective inversion and centering of the two light groups -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

theorem turn_upper (hp : Bound ordinary P (6*n)) (hl : Bound (inward 13 9) P (-(13*(4*n)))) :
    Bound (dir 4 13) (turn (6*n) P) (26*n) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := turn_hit hd
  have ht := hl u hu
  have he := hp u hu
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr he),wt_ordinary,
    degree_pair,Nat.cast_add]
  omega


theorem loose (hp : Bound (dir 4 13) P (26*n)) : Bound (dir 2 7) P (14*n) := by
  intro d hd
  have h := hp d hd
  rw [wt_dir] at h ⊢
  omega

structure Tight (D : Duo K) (n : ℕ) (P : Plane K) : Prop where
  upper : Bound (dir 4 13) P (26*n)
  both : D.Both 6 (6*n) P

theorem Tight.good (h : Tight δ n P) : Light.Good δ n P := ⟨loose h.upper,h.both⟩

theorem upper (w : Polynomial K) : Bound (dir 4 13) (along w) (4*w.natDegree) := by
  intro m hm
  have h₁ := along_bound w m hm
  have h₂ := along_degree (le_refl w.natDegree) 13 m hm
  rw [wt_axis] at h₁
  rw [wt_dir] at h₂ ⊢
  omega

theorem Tight.move (h : Tight δ n P) (hG : G.natDegree ≤ 3) :
    Tight (FourFive.duoMove δ G) n (Twisted.moveBy G P) :=
  ⟨h.upper.subst (bound_x _ _) ((bound_y _ _).sub ((SevenNine.upper G).mono
    (by rw [dir_one]; omega))),(FourFive.move h.good G hG).both⟩

variable [CharZero K] [IsAlgClosed K]

theorem Column.probe (h : Column P Q f J) (hz : z ≠ 0) (ht : f.rootMultiplicity z = 1) :
    ∃ v : Probe K, v.z = z⁻¹ ∧ Deep 6 42 (v.app (turn 42 P)) ∧
      Deep 6 54 (v.app (turn 54 Q)) := by
  have hs : Starts (center z P) 7 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ht])
  exact probes (a := 6) (E := 42) (F := 54) (c := 5) h.left h.right hs hz (by decide)
    rfl (by decide) h.eqn h.jn (by decide +kernel)

theorem Column.pair (h : Column P Q f J) :
    ∃ (D : Duo K) (U V : Plane K) (j : K), j ≠ 0 ∧
      Tight D 7 U ∧ Tight D 9 V ∧ MonicY U 14 ∧ MonicY V 18 ∧
      Bound ordinary U 42 ∧ Bound ordinary V 54 ∧
      localJac 42 54 U V = C j*(x K^91*y K^3) := by
  obtain ⟨t,w,ht,hw,htw,h₁,h₂⟩ := h.lights
  obtain ⟨v₁,hv₁,hp₁,hq₁⟩ := h.probe ht h₁
  obtain ⟨v₂,hv₂,hp₂,hq₂⟩ := h.probe hw h₂
  let D : Duo K := ⟨v₁,v₂,by rw [hv₁,hv₂]; exact inv_injective.ne htw⟩
  have hu := turn_upper (n := 7) h.left h.tie.first
  have hv := turn_upper (n := 9) h.right h.tie.second
  obtain ⟨a,ha,hm⟩ := FourFive.monic (loose hu) (FourFive.reverse_coeff (n := 7) h.left h.monic.ne_zero h.degree h.heavy h.first)
  obtain ⟨b,hb,hk⟩ := FourFive.monic (loose hv) (FourFive.reverse_coeff (n := 9) h.right h.monic.ne_zero h.degree h.heavy h.second)
  have hp : D.Both 6 42 (turn 42 P) := ⟨hp₁,hp₂⟩
  have hq : D.Both 6 54 (turn 54 Q) := ⟨hq₁,hq₂⟩
  refine ⟨D,C a*turn 42 P,C b*turn 54 Q,a*b*(-J),mul_ne_zero (mul_ne_zero ha hb)
    (neg_ne_zero.mpr h.jn),⟨hu.C_mul a,hp.dvd (dvd_mul_left _ _)⟩,
    ⟨hv.C_mul b,hq.dvd (dvd_mul_left _ _)⟩,hm,hk,h.left.turn_bound.C_mul a,
    h.right.turn_bound.C_mul b,?_⟩
  rw [localJac_scale,turn_source_pow (m := 3) h.left h.right h.eqn (by decide),
    ← mul_assoc,← map_mul]


structure Centered (P Q : Plane K) (D : Duo K) (G : Polynomial K) (j : K) : Prop where
  left : Tight D 7 P
  right : Tight D 9 Q
  hp : MonicY P 14
  hq : MonicY Q 18
  zero : slice P 13 = 0
  jn : j ≠ 0
  degree : G.natDegree ≤ 3
  original : G = 0 → Bound ordinary P 42 ∧ Bound ordinary Q 54
  equation : localJac 42 54 P Q = C j*(x K^91*moveY G^3)

theorem Column.centered (h : Column P Q f J) :
    ∃ U V : Plane K, ∃ D G j, Centered U V D G j := by
  obtain ⟨D,U,V,j,jn,hu,hv,hm,hk,hd,hd',he⟩ := h.pair
  obtain ⟨G,hg,hh⟩ := Twisted.center_of_monic (n := 13) hm
  have hl := hg.trans (slice_bound (m := 3) hu.good.upper (by decide))
  refine ⟨_,_,_,G,j,hu.move hl,hv.move hl,Twisted.monic_move hm _,
    Twisted.monic_move hk _,hh,jn,hl,?_,moveY_source he G⟩
  intro hz
  rw [hz]
  simpa [Twisted.moveBy,moveY] using And.intro hd hd'

end J2.SevenNine
