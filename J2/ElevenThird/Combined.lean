module

public import J2.ElevenThird.Twist
public import J2.ElevenThird.Origin
public import J2.Eleven.Obstruction
public import J2.ElevenFive.Setup

/-! # Transporting the cubic condition through reflection and both normalizations -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def Reversed (f p N H : K[X]) (c d : K) :=
  Condition (reflect 12 f) (reflect 12 p) (reflect 28 N) (reflect 28 H) c d

structure Combined (f p N Z H : K[X]) (c d : K) : Prop extends Packet f p N Z H c d where
  third : Reversed f p N H c d

theorem reflect_scale (ha : a ≠ 0) (u : K) (n : ℕ) (hf : f.natDegree ≤ n) :
    reflect n (C u*Good.dilate a f) = twist a u n (reflect n f) := by
  have hr := Eleven.reflect_dilated
    (natDegree_reflect_le.trans (max_le le_rfl hf) : (reflect n f).natDegree ≤ n) ha
  rw [reflect_reflect] at hr
  rw [reflect_C_mul,hr,twist,map_mul,← mul_assoc]

theorem Combined.change (h : Combined f p N Z H c d) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Combined (C u*Good.dilate a f) (C (u*v*a^25)*Good.dilate a p)
      (C v*Good.dilate a N) (C (u*v^2*a^50)*Good.dilate a Z)
      (C (v^2*a^25)*Good.dilate a H) (v*a^26*c) (v^2*a^51*d) := by
  refine ⟨h.toPacket.change ha hu hv,?_⟩
  rw [Reversed,reflect_scale ha _ _ (h.df.trans (by decide)),reflect_scale ha _ _ h.dp,
    reflect_scale ha _ _ (h.dn.trans (by decide)),reflect_scale ha _ _ (h.dw.trans (by decide))]
  have hh := Condition.change h.third ha u v
  simpa only [twist,mul_assoc,← pow_add] using hh

theorem Combined.scale (h : Combined f p N Z H c d) (hu : u ≠ 0) (hv : v ≠ 0) :
    Combined (C u*f) (C (u*v)*p) (C v*N) (C (u*v^2)*Z) (C (v^2)*H) (v*c) (v^2*d) := by
  simpa [Good.dilate] using h.change one_ne_zero hu hv

def ExistsCombined (f : K[X]) := ∃ p N Z H c d, Combined f p N Z H c d

theorem ExistsCombined.change (h : ExistsCombined f) (ha : a ≠ 0) :
    ExistsCombined (Good.dilate a f) := by
  obtain ⟨p,N,Z,H,c,d,h⟩ := h
  have hh := h.change ha one_ne_zero one_ne_zero
  rw [map_one,one_mul] at hh
  exact ⟨_,_,_,_,_,_,hh⟩

theorem solution [CharZero K] [IsAlgClosed K] {P Q R : Plane K} (h : Data P Q R f J) :
    ∃ (f g : K[X]) (κ : K), Pure f g κ ∧ ExistsCombined f := by
  obtain ⟨A,B,p,N,Z,H,c,d,ha,hp,he⟩ := origin h
  have hu := (rev_normal ha.da (by decide)).1
  have hc : Combined (reflect 12 A) (reflect 12 p) (reflect 28 N) (reflect 15 Z)
      (reflect 28 H) c d :=
    ⟨hp.reverse ha.za,by simpa only [Reversed,reflect_reflect] using he⟩
  exact ⟨_,_,_,ha.pure,_,_,_,_,_,_,hc.scale hu one_ne_zero⟩

end J2.ElevenThird
