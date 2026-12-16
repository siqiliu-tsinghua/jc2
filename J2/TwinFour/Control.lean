module

public import J2.TwinFour.Bracket

/-! # Bounding the square identity by differentiation at a regular light arc -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

structure Test (σ : Plane K →+* RatPlane K) (P : Plane K) : Prop where
  const : σ.comp MvPolynomial.C = base K
  first : Limited 0 (σ q.Z)
  second : Limited 1 (σ q.H)
  extra : Limited 1 (σ q.R)
  regular : Limited 0 (σ P)
  bracket : Limited 5 (σ (jac P q.H))

theorem test (hl : Limited 0 (q.light (path g) P)) : q.Test (q.light (path g)) P :=
  ⟨q.probe_C _ _,(q.Z_pole _).bound,(q.H_pole _).bound,(q.R_pole _).bound,hl,
    q.arc_bracket hl⟩

variable {q}

theorem Test.reverse (h : q.flip.Test σ P) : q.Test σ P := by
  obtain ⟨hc,hz,hh,hr,hp,hj⟩ := h
  rw [flip_Z] at hz
  rw [flip_H] at hh hj
  rw [flip_R,map_neg] at hr
  refine ⟨hc,hz,hh,?_,hp,hj⟩
  simpa only [zero_sub,neg_neg] using (Pole.zero 1).bound.sub hr

theorem Test.scalar (h : q.Test σ P) (c : K) : Limited 0 (σ (MvPolynomial.C c)) := by
  have he : σ (MvPolynomial.C c) = embed K (MvPolynomial.C c) :=
    DFunLike.congr_fun h.const c
  rw [he]
  exact (Pole.regular _).bound

theorem Test.poly (h : q.Test σ P) (hd : f.natDegree ≤ n) : Limited n (σ (q.val f)) := by
  obtain ⟨_,hh⟩ := h.second
  exact (hh.value h.const hd q.Z).bound

theorem Test.speed_bound (h : q.Test σ P) : Limited 1 (σ q.velocity) := by
  have h₂ : Limited 0 (2:RatPlane K) := by simpa only [map_ofNat] using (Pole.regular (2:Plane K)).bound
  have hs : Limited 1 (σ q.side) := by
    simp only [side,F,map_sub,map_mul,subst_y,subst_x,subst_C,sq]
    exact (((h.first.mul h.first).sub ((h.scalar _).mul h.first)).mono (by decide)).sub h.second
  rw [velocity,map_sub,map_mul,map_mul,map_mul,map_sub,map_mul,map_ofNat]
  exact (((h₂.mul h.first).sub (h.scalar _)).mul hs).sub
    (((h₂.mul (h.scalar _)).mul (h.scalar _)).mono (by decide))

theorem Test.slope_bound (ht : q.Test σ (q.small f g h G)) :
    Limited (max 5 (1+G.natDegree)) (σ (q.slope f g)) := by
  have hb := ht.bracket
  rw [small_jac,map_mul] at hb
  have hl := hb.mul (ht.scalar (-q.gap)⁻¹)
  rw [factor,mul_right_comm,← map_mul,← map_mul MvPolynomial.C,mul_inv_cancel₀ (neg_ne_zero.mpr q.gap_ne),
    map_one,map_one,one_mul,map_add,map_mul] at hl
  have hv := ht.speed_bound.mul (ht.poly (le_refl G.natDegree))
  simpa only [add_sub_cancel_right] using (hl.mono (le_max_left _ (1+G.natDegree))).sub
    (hv.mono (le_max_right 5 _))

theorem Test.obstruction (ht : q.Test σ (q.small f g h G)) (hf : f.natDegree = 8) :
    Limited ((max 5 (1+G.natDegree)+max 5 (1+G.natDegree)-2)+2)
      (σ (obstruction q.Z q.H q.R (Quartic.disc f g h) (4*f*G))) := by
  have hs := ht.slope_bound
  have h₄ : Limited 0 (4:RatPlane K) := by simpa only [map_ofNat] using (Pole.regular (4:Plane K)).bound
  rw [completed,map_sub,map_mul,map_mul,map_mul,map_ofNat,map_pow,map_pow,sq,sq]
  exact ((((h₄.mul (ht.poly hf.le)).mul ht.regular).mul (ht.extra.mul ht.extra)).mono
    (by omega)).sub ((hs.mul hs).mono (by omega))

variable [CharZero K]

theorem remove_extra {D F : K[X]} (hl : Limited 0 (q.light (path f) (q.small g h G D)))
    (hr : Limited 0 (q.flip.light (path F) (q.small g h G D))) (hd : g.natDegree = 8)
    (hD : D.natDegree ≤ 7) :
    D = 0 ∧ (Quartic.disc g h G).natDegree ≤ 8 := by
  have ht := q.test hl
  have hv := (q.flip.test hr).reverse
  have hs : Signs (q.light (path f)) (q.flip.light (path F)) q.H q.R := by
    have hp := q.flip.H_pole (path F)
    have hq := q.flip.R_pole (path F)
    rw [flip_H] at hp
    rw [flip_R,map_neg] at hq
    obtain ⟨T,he,hT⟩ := hq
    refine ⟨ht.const,hv.const,⟨_,q.leading_ne,q.H_pole _,q.R_pole _⟩,
      ⟨_,q.flip.leading_ne,hp,-T,?_,?_⟩⟩
    · rw [map_neg,← he,mul_neg,neg_neg]
    rw [map_neg,hT]
  obtain ⟨ha,hb⟩ := hs.estimate (by omega) (ht.obstruction hd) (hv.obstruction hd)
  have he : D = 0 := by
    by_contra hn
    have hg := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
    rw [mul_assoc,natDegree_mul (by norm_num : (4:K[X]) ≠ 0) (mul_ne_zero hg hn),
      natDegree_ofNat,natDegree_mul hg hn] at hb
    omega
  rw [he,natDegree_zero] at ha
  exact ⟨he,ha⟩

theorem symmetric_first [IsAlgClosed K] (h : q.Sector P Q f J) (h' : q.flip.Sector P Q f J)
    (hp : back 36 P = form q.Z q.H q.R U V) (b : Box U V 0 7) :
    V = 0 ∧ (Quartic.disc (coeffX U 2) (coeffX U 1) (border U)).natDegree ≤ 8 := by
  obtain ⟨p,hl,_⟩ := h.path
  obtain ⟨r,hr,_⟩ := h'.path
  rw [hp,q.small_eq b.first b.second] at hl hr
  have hb : (border V).natDegree ≤ 7 := by simpa using coeff_bound (m := 7) b.low 0
  obtain ⟨he,hd⟩ := remove_extra hl hr b.top hb
  exact ⟨(constant_eq b.second).trans (by rw [he,map_zero]),hd⟩

end Atlas

end J2.TwinFour
