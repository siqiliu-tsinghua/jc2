module

public import J2.Sixteen380.Five
public import J2.Fourteen23.Translation
public import J2.GD.Jet.Amplitude

/-! # Transporting the normalized angular invariant to the weighted moment -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H : Plane K} {f g A B l : K[X]} {J u v z t : K}
open scoped Classical

open GD FivePair

def common (J : K) := (128*(4*J))^2/(20^2*4^11)

def Angle (k : K) := Check.Horner.val k FivePair.Exact.angle = 0

variable [CharZero K] [IsAlgClosed K]

private theorem leading_signature (h : TwoEighty.Five A B f g u J)
    (hw : Amplitude A (C t^2*(X^2*B)) v) :
    ∃ k m, v = t^2*k ∧ Signature u J k m := by
  obtain ⟨a,c,d,e,s,hs⟩ := normalize h
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 3 (by decide : 0 < 4) h.jet.base
  obtain ⟨k,hk⟩ := Fourteen23.amp (A := A) (by rw [h.da]; decide) (X^2*B)
  have he : Amplitude (A^1) (X^2*B^1) k := by simpa using hk
  have hu := h.amplitude (by decide) (d := 2) (by decide) (by decide) rfl rfl he hl
  have hk' : k = u*s^2/4 := by
    rw [hu,(hs.fourth hl).2,pow_one,pow_one,pow_succ u 4,mul_div_cancel_left₀ _
      (pow_ne_zero 4 h.unit)]
    ring
  rw [← map_pow] at hw
  refine ⟨k,u^2*c*s^3/2,hw.unique (hk.scale _),?_⟩
  rw [hk']
  exact signature h hs

omit [IsAlgClosed K] in
private theorem from_signature {a k m : K} (h : Signature (t^5*a) (4*J) k m)
    (hv : v = t^2*k) :
    ∃ d, Angle d ∧ v^11*d*t^13*a^7 = common J := by
  obtain ⟨hu,s,c,w,hs,hk,_,he,hd,_⟩ := h
  refine ⟨w^2,hd,?_⟩
  rw [hv,hk,common,he]
  ring

theorem Five.amplitude_of_face (h : Face 4 5 4 3 16 P Q f J)
    (hf : f = nodes (group f 5)^5*(X-C t)) (hz : z ∈ group f 5)
    (hv : Value (center z P) (center z (vertical (nodes (group f 5)^2)*Q)) 20 256 6 v) :
    ∃ d, Angle d ∧
      v^11*d*((derivative (nodes (group f 5))).eval z)^13*(z-t)^7 = common J := by
  have ho := (mem_group (by decide)).mp hz
  have hc := h.chart ho (by decide)
  obtain ⟨U,V,path,h',s⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 3 4) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have hg := hf
  rw [nodes_split hz,mul_pow,mul_assoc] at hg
  have form := s.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  rw [eval_mul,eval_pow,← nodes_derivative hz,eval_sub,eval_X,eval_C] at form
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at form
  obtain ⟨f₀,g₀,ht⟩ := form.compress (by norm_num [h.jn]) (by decide)
    (by decide) (by decide) (q := 11) rfl
  let G := vertical (nodes ((group f 5).erase z)^2)
  have he : center z (vertical (nodes (group f 5)^2)*Q) =
      center z G*(y K^2*center z Q) := by
    rw [nodes_split hz,mul_pow,map_mul vertical,map_pow vertical,map_sub,vertical_X,vertical_C,
      map_mul,map_mul,map_pow,map_sub]
    simp only [G,center,subst_y,subst_C,add_sub_cancel_right]
    ring
  rw [he] at hv
  have hg' : Bound (inward 3 4) (center z G) (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa using nonpos (center z G) 3 4
  obtain ⟨hy,hl⟩ := (MomentOrder.y_lead K 3 4 2).1.initial_mul s.second
  obtain ⟨hb,hm⟩ := hg'.initial_mul hy
  rw [zero_add] at hb hm
  obtain ⟨T,hT,hr,hd⟩ := hv.leading (by decide) s.ap s.bp s.first hb rfl (by decide) form.da
  rw [hm,initial_unit G s.ap s.bp,hl,(MomentOrder.y_lead K 3 4 2).2,
    show border G = _ from border_vertical _,eval_pow,← nodes_derivative hz,map_pow] at hd
  obtain ⟨k,m,hk,hs⟩ := leading_signature ht (Amplitude.of_lead form.da (by decide) hT hr hd)
  exact from_signature hs hk

theorem Five.amplitude (h : Five P Q R f J)
    (hf : f = nodes (group f 5)^5*(X-C t)) (hz : z ∈ group f 5)
    (hv : Value (center z P) (center z (vertical (nodes (group f 5)^2)*Q)) 20 256 6 v) :
    ∃ d, Angle d ∧
      v^11*d*((derivative (nodes (group f 5))).eval z)^13*(z-t)^7 = common J :=
  Five.amplitude_of_face h.toData.toFace hf hz hv

end J2.Sixteen380
