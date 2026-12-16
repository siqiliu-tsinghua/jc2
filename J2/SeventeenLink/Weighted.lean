module

public import J2.SeventeenLink.Conic
public import J2.FourClusters.Descent
public import J2.Moment.FactorWeight
public import J2.Residue.FirstWidth
public import J2.OneFifty.Endgame
public import J2.Residue.ReadZoom

/-! # A weighted moment determined by the quadratic term of the exterior arc -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

def weight (a b : K) : Plane K := y K^3*conic a b

def inner (a b : K) : Plane K := y K^3*(x K*vertical (symbol a b)-y K)

namespace Gap
variable (h : Gap 27 1 21 27 3 U V P Q)
include h

/-- The weighted numerator gains three orders at the exterior place.
The pole inequality then leaves the entire residue at zero. -/
theorem weighted (hw : (border U).rootMultiplicity 1 = 12)
    (hf : f.eval 0 = 1) (ht : Bound (inward 4 1) (translateY f U) (-48)) :
    Value U (weight (f.coeff 1) (f.coeff 2)*V) 42 400 34 0 := by
  let W := weight (f.coeff 1) (f.coeff 2)
  have hv : Level (dir 1 1) (W*V) 86 :=
    ((((bound_y K _).pow 3).mul (conic_bound _ _)).mul h.right).mono (by decide)
  obtain ⟨B,R,hr,he⟩ := above_level h.left hv h.nonzero h.degree (by decide)
    (by decide) (i := 34) (N := 400) (by decide)
  have hz := (hr.full_order (by decide) h.nonzero h.degree 0).trans h.order
  suffices Value (center 0 U) (center 0 (W*V)) 42 400 34 (entry R 34 53) by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using this
  refine hr.select_local hz (by decide) (by decide) (by decide) ?_
  intro t k v ht₀ hk ho hh
  obtain rfl : t = 1 := by
    by_contra hn
    have hl := three_orders h.nonzero ht₀ hn zero_ne_one
    rw [h.order,h.degree,ho,hw] at hl
    omega
  obtain rfl : k = 12 := ho.symm.trans hw
  obtain ⟨A,S,hs,ha,rfl⟩ := FourClusters.recenter_value hh hk hf
  rw [map_mul] at hs
  have hg : x K^3 ∣ zoom 4 1 (translateY f W) := by
    unfold W weight
    rw [map_mul,map_mul]
    exact dvd_mul_of_dvd_right ⟨_,zoom_eq (a := 4) (b := 1) (m := 3) (conic_deep hf)⟩ _
  by_contra hn
  have hl := hs.factor_weight hk ha (by decide) hn (translated h.source f)
    (by decide) (by decide : 0 < 4) (by decide : 0 < 1) (by decide) ht hg
  norm_num at hl

omit [CharZero K] [IsAlgClosed K] in
theorem numerator (a b : K) :
    zoom 1 1 (weight a b*V) = x K^67*(inner a b*Q) := by
  have hv : zoom 1 1 V = x K^63*Q := h.second
  unfold weight inner
  rw [map_mul,map_mul,map_pow,conic_zoom,hv,
    show zoom 1 1 (y K) = x K*y K by simp [zoom]]
  ring

theorem select (g : Seventeen.Marked 21 P Q F J)
    (hw : (border U).rootMultiplicity 1 = 12)
    (hf : f.eval 0 = 1) (ht : Bound (inward 4 1) (translateY f U) (-48)) :
    Value P (inner (f.coeff 1) (f.coeff 2)*Q) 34 100 8 0 := by
  have hh := h.weighted hw hf ht
  obtain ⟨hu,hp⟩ := read_at h.first
  obtain ⟨B,R,hr,he⟩ := hh.zoom_to (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) hu (h.numerator _ _) (j := 8) rfl (M := 100) (by decide)
  unfold Cluster.focus at hr
  rw [hp] at hr
  have hb : border B = border P :=
    hr.border_of_degree (by decide) (by rw [g.first]; exact g.monic.pow _)
      (by rw [g.first,natDegree_pow,g.degree]) (one_ne_zero (α := K)) (by simp)
  have hm (z : K) : (border B).rootMultiplicity z = 2*F.rootMultiplicity z := by
    rw [hb,g.first,order_pow g.monic.ne_zero]
  have hv := hr.select_power (i := 8) (show (border B).rootMultiplicity 0 = 34 by
    rw [hm,g.root]) (by decide) (by decide) (by decide) (g.source.multiple _) (by
      intro z hz _
      rw [hm]
      have := g.light z hz
      norm_num
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

end Gap

variable {T₀ : ℕ → ℕ → K}

omit [CharZero K] [IsAlgClosed K] in
theorem moment_identity (t : Seventeen.Values P Q T₀) (h : Seventeen.Site P Q F G S u J)
    (hv : Value P (inner a b*Q) 34 100 8 0) : T₀ 8 4 = -b*T₀ 7 3 := by
  have h₄ := (t 7 (by decide) 4).early (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) h.p (n := 55) ((Seventeen.weight_y K 4).mul h.q) (by decide) (by decide)
  have h₅ := (t 7 (by decide) 5).early (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) h.p (n := 56) ((Seventeen.weight_y K 5).mul h.q) (by decide) (by decide)
  have hw := ((((t 7 (by decide) 5).pad 1 1).add
    ((t 7 (by decide) 4).pad (-a) 1)).add ((t 7 (by decide) 3).pad (-b) 1)).add
      ((t 8 (by decide) 4).pad (-1) 0)
  have he : Value P (inner a b*Q) 34 100 8
      (1*T₀ 7 5 + -a*T₀ 7 4 + -b*T₀ 7 3 + -1*T₀ 8 4) := by
    convert hw using 1
    simp only [inner,symbol,map_pow,map_mul,map_sub,vertical_C,vertical_X,map_one,map_neg]
    ring
  have hh := he.unique hv (by decide)
  rw [h₄,h₅] at hh
  linear_combination -hh

theorem Gap.moments (h : Gap 27 1 21 27 3 U V P Q) (g : Seventeen.Marked 21 P Q F J)
    (hw : (border U).rootMultiplicity 1 = 12)
    (hf : f.eval 0 = 1) (ht : Bound (inward 4 1) (translateY f U) (-48))
    (t : Seventeen.Values P Q T₀) :
    T₀ 7 2 = 0 ∧ T₀ 7 1 = 0 ∧ T₀ 8 4 = -(f.coeff 2)*T₀ 7 3 := by
  obtain ⟨_,_,_,s⟩ := g.site
  refine ⟨Marked.zero g t (by decide) ?_,Marked.zero g t (by decide) ?_,
    moment_identity t s (h.select g hw hf ht)⟩
  · exact h.read (k := 31) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl (by decide)
  · exact h.read (k := 30) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl (by decide)

end J2.SeventeenLink
