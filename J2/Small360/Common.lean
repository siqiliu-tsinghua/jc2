module

public import J2.Small360.Clocks
public import J2.Small360.Triple

/-! # A synchronized normalization of the fivefold clocks -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem common_clock {S : K[X]}
    (h : Clock (4*v) (2*(5*v)) (C (u^2)*f^2) S (-1)) (hv : 0 < v)
    (hu : u ≠ 0) (hf : f.Monic) :
    Clock 4 5 f (C (-2*(v:K))*S) 1 := by
  have hx := h.of_power (by decide : 0 < 2) (by omega) hf.ne_zero (pow_ne_zero _ hu)
  refine ⟨by decide,by decide,hf.ne_zero,one_ne_zero,?_⟩
  rw [derivative_mul,derivative_C,zero_mul,zero_add]
  have he := hx.eqn
  norm_num [map_ofNat] at he ⊢
  have hb : 2*C (1/2:K) = 1 := by
    rw [← map_ofNat (Polynomial.C : K →+* K[X]),← map_mul]
    norm_num
  linear_combination -2*he + f*hb

theorem ClusterAt.ray (s : ClusterAt P Q D c a v z U V H)
    (h : Frame P Q R f J D c B a v) (hz : z ∈ f.roots.toFinset) :
    ∃ t : Ray P (↑(2*D:ℕ)) c (border P), t.A = (↑(2*(5*v):ℕ)) ∧
      t.d = ↑(4*v:ℕ) ∧ t.b = 1 ∧
      t.p = C ((amplitude f 5 z)^2)*(sectionPoly H)^2 := by
  have hg := h.data.toFace.chart (h.order hz) h.setup.heavy
  obtain ⟨t,_,_,ht,he,hd,hp⟩ := split_ray hg s.path s.chart s.tie h.setup.cut s.shape s.proper
  refine ⟨t,he,hd,by simpa using ht,?_⟩
  have hw := (s.child h.setup h.data.toFace (h.order hz)).first
  rw [focus,s.tie.first.border_reindex,mul_pow,← map_pow] at hw
  exact hp.trans hw

variable {U' V' H' : K → Plane K}
namespace Frame
variable (h : Frame P Q R f J D c B a v)
    (s : ∀ z ∈ f.roots.toFinset, ClusterAt P Q D c a v z (U' z) (V' z) (H' z))
include h s
theorem clocks :
    ∃ y : K, y ≠ 0 ∧ ∀ z ∈ f.roots.toFinset, ∃ S, Clock 4 5 (sectionPoly (H' z)) S 1 ∧
      S.leadingCoeff^5 = y*(amplitude f 5 z)^4 := by
  obtain ⟨r,_,_,hr,hd,_⟩ := h.origin.ray
  obtain ⟨x,hx,hw⟩ := r.shared (finish_ray r h.origin.chart rfl rfl rfl) (by omega)
  have hv := h.setup.index
  have hn : -2*(v:K) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨(-2*(v:K))^5*x,mul_ne_zero (pow_ne_zero _ hn) hx,?_⟩
  intro z hz
  have g := (s z hz).child h.setup h.data.toFace (h.order hz)
  obtain ⟨t,ht,hd,hb,hp⟩ := (s z hz).ray h hz
  obtain ⟨S,hs,hL⟩ := hw t (by omega)
  rw [ht,hd,Int.toNat_natCast,Int.toNat_natCast,hp,hb,Int.cast_one] at hs
  rw [hp,leadingCoeff_mul,leadingCoeff_pow,g.monic.leadingCoeff,leadingCoeff_C] at hL
  refine ⟨_,common_clock hs (by omega) g.unit g.monic,?_⟩
  rw [leadingCoeff_mul,leadingCoeff_C,mul_pow,hL]
  ring

end Frame

end J2.Small360
