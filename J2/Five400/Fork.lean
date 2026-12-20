module

public import J2.Five400.Moment
public import J2.Poles.Cancel
public import J2.Residue.Combine
public import J2.Coefficients.Horizontal
public import J2.OneNinetyTwo.Satellite
public import J2.Integral364.Alone

/-! # The triple branch over each of the five roots -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


def stem (w a : K) := (X-C w)^3*(X-C a)

abbrev inner (n : ℕ) (z : K) (P : Plane K) := focus 1 1 n (center z P)

structure Fork (P Q : Plane K) (z u J w a : K) : Prop where
  tie : Tie (center z P) (center z Q) 3 4 4 1 1
  un : u ≠ 0
  sep : w ≠ a
  first : border (inner 12 z P) = (C u*stem w a)^3
  second : border (inner 16 z Q) = (C u*stem w a)^4
  jac : localJac 48 64 (inner 12 z P) (inner 16 z Q) = MvPolynomial.C J*x K^100
  child : Chart (center w (inner 12 z P)) (center w (inner 16 z Q)) 3 4 16 12 3

theorem Scene.fork (g : Scene P Q R f l J) (hz : z ∈ f.roots.toFinset) :
    ∃ w a, Fork P Q z (amplitude f 4 z) J w a := by
  obtain ⟨H,t,c,s,w,hw⟩ := quartic g.data.toFace g.common (g.order hz)
  obtain ⟨hm,hd,⟨α,_,hp⟩,⟨β,_,hq⟩⟩ := s.normalized t
  obtain ⟨a,hwa,hs⟩ := last_linear hm hd hw
  obtain ⟨L,hL,hne⟩ := order_factor g.data.monic.ne_zero z
  rw [g.order hz] at hL
  rw [amplitude_factor hL]
  refine ⟨w,a,t,hne,hwa,?_,?_,?_,?_⟩
  · have htop : (border (inner (3*4) z P)).coeff (3*4) = (L.eval z)^3 :=
      (t.first.initial_top t.bp).trans (centered_top g.data.first hL)
    have hv := (hm.pow 3).coeff_natDegree
    rw [natDegree_pow,hd] at hv
    unfold inner at htop ⊢
    rw [hp,coeff_C_mul,hv,mul_one] at htop
    simp only [hp,htop,hs,stem,mul_pow,map_pow]
  · have htop : (border (inner (4*4) z Q)).coeff (4*4) = (L.eval z)^4 :=
      (t.second.initial_top t.bp).trans (centered_top g.data.second hL)
    have hv := (hm.pow 4).coeff_natDegree
    rw [natDegree_pow,hd] at hv
    unfold inner at htop ⊢
    rw [hq,coeff_C_mul,hv,mul_one] at htop
    simp only [hq,htop,hs,stem,mul_pow,map_pow]
  · have he := inward_source t.first t.second (g.data.toFace.centered z)
    norm_num at he
    exact he
  · exact (g.data.toFace.chart (g.order hz) (by decide)).child t c s w
      ((unit_order (s.col_ne t.bp) w).symm.trans hw) (by decide)

structure Site (P Q U V : Plane K) (z u J w a : K) : Prop extends Fork P Q z u J w a where
  path : Shifts 3 4 12 3 (center w (inner 12 z P)) (center w (inner 16 z Q)) U V
  chart : Chart U V 3 4 16 12 3
  last : Tie U V 3 4 3 5 1

theorem Scene.site (g : Scene P Q R f l J) (hz : z ∈ f.roots.toFinset) :
    ∃ w a U V, Site P Q U V z (amplitude f 4 z) J w a := by
  obtain ⟨w,a,h⟩ := g.fork hz
  obtain ⟨U,V,t,c,r⟩ := h.child.forced (by decide +kernel) (by decide : Nat.Coprime 5 1) rfl
  exact ⟨w,a,U,V,h,t,c,r⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Fork.centered (h : Fork P Q z u J w a) :
    localJac 48 64 (center w (inner 12 z P)) (center w (inner 16 z Q)) =
      MvPolynomial.C J*x K^100 := by
  rw [center,localJac_subst_y,h.jac]; simp [y]

abbrev corner (n : ℕ) (U : Plane K) := focus 5 1 n U

omit [IsAlgClosed K] in
theorem Site.pair (h : Site P Q U V z u J w a) :
    EndForm 3 4 3 1 (border (corner 9 U)) (border (corner 12 V)) (u*(w-a)) J := by
  have he := h.last.endForm h.chart h.path h.first h.second h.centered
    (show C u*stem w a = (X-C w)^3*(C u*(X-C a)) by unfold stem; ring)
    (d := 1) rfl (by decide) rfl
  simp only [eval_mul,eval_C,eval_sub,eval_X,Nat.cast_one,one_mul,div_one] at he
  exact he

omit [CharZero K] [IsAlgClosed K] in
theorem Site.equation (h : Site P Q U V z u J w a) :
    localJac 3 4 (corner 9 U) (corner 12 V) = MvPolynomial.C J := by
  have he := inward_source h.last.first h.last.second (h.path.keep h.centered)
  norm_num at he
  exact he

theorem Fork.triple (h : Fork P Q z u J w a)
    (hi : i ≤ 31) (hv : AtIndex (inner 12 z P) (G*inner 16 z Q) 12 256 i v) :
    Value (center w (inner 12 z P)) (center w G*center w (inner 16 z Q)) 9 256 i v := by
  have hs : Source (inner 12 z P) (inner 16 z Q) 48 64 12 := ⟨J,h.jac⟩
  rw [← map_mul]
  exact hv.only (k := 9) (l := 3) (by decide) (by decide) (by omega)
    (pow_ne_zero 3 h.un) h.sep (by rw [h.first,stem,mul_pow,mul_pow,← pow_mul,map_pow])
    (hs.multiple G) (by decide) (by omega)

omit [IsAlgClosed K] in
theorem Site.nonzero (h : Site P Q U V z u J w a) (hj : J ≠ 0)
    (hv : AtIndex (corner 9 U) (corner 12 V) 9 64 0 v) : v ≠ 0 := by
  intro he
  obtain ⟨T,hT,hr,hd⟩ := hv.leading (by decide) (by decide) h.pair.da (by simp)
  rw [h.pair.da] at hT hr
  rw [he,zero_mul] at hr
  rw [coeffX_zero] at hd
  refine Integral364.no_zero h.pair hj ?_ hr hd
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hT)

end J2.Five400
