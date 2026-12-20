module

public import J2.Fourteen392.Trial
public import J2.Fourteen392.Actual

/-! # 用九行证书排除非零解 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

variable [CharP K 29] {U V : Elem c} {p : Shape K} {u v b z w η J j d t : K}
    {S : K[X]} {g k M : Row K} {D : Chart} {T : Trial}

theorem reciprocal_ok (h : Sound c x) (hu : Rep x U u) (hv : Rep x V v)
    (he : (U*V-1).vanish = true) : Rep x V u⁻¹ := by
  have hm := sub_eq_zero.mp (((hu.mul hv h).sub (Rep.one x) h).vanish he)
  rw [inv_eq_of_mul_eq_one_right hm]
  exact hv

theorem pack_ok (h : Sound c x) (hb : Rep x U b) (big : Bool) :
    OnShape x (Chart.dataAt big U) (site big b) := by
  cases big
  · exact ⟨hb,Rep.one x,Rep.zero x,Rep.zero x⟩
  · exact ⟨hb.eval threeC h,hb,hb.eval threeA h,Rep.one x⟩

theorem OnShape.total (P : Shape (Elem c)) (hp : OnShape x P p) (h : Sound c x) :
    Rep x P.total p.total :=
  ((hp.c.add hp.b h).add hp.a h).add hp.e h

theorem Trial.eliminate (he : T.test D = true) (hx : monicVal (x^9) D.f = 0)
    (hb : val (x^9) D.pos = b) (hz : val (x^9) D.angle = z) (hs : x = η*(b+z))
    (hp : site D.big b = p) (hw : w = val z (turn D.i)) (hj : J = val z constantJ)
    (ha : Joined (C p.c⁻¹*p.poly) S (p.c⁻¹*p.total) η z w J j d t g k M)
    (hn : t ≠ 0 ∨ d ≠ 0 ∨ S ≠ 0) (hm : Amps D.big p J M) : False := by
  simp only [Trial.test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hc,hu⟩,hy⟩,he⟩,hd⟩,hπ⟩,hr⟩ := he
  have h : Sound (D.plan 9) x := sound_of_root D.reciprocal hc (by omega) hx
  have rb := Rep.series (c := D.plan 9) x 9 D.pos
  have rz := Rep.series (c := D.plan 9) x 9 D.angle
  rw [hb] at rb
  rw [hz] at rz
  have rp := pack_ok h rb D.big
  rw [hp] at rp
  have rw' := rz.eval (turn D.i) h
  rw [← hw] at rw'
  have rJ := rz.eval constantJ h
  rw [← hj] at rJ
  have ru := reciprocal_ok h rp.c (Rep.series x 9 T.u) hu
  have rh := ru.mul (rp.total _ h) h
  have ry := reciprocal_ok h rh (Rep.series x 9 T.y) hy
  have re := Rep.series (c := D.plan 9) x 9 T.e
  have he' := sub_eq_zero.mp ((((rb.add rz h).mul re h).sub (Rep.one x) h).vanish he)
  have rη := (Rep.X x).mul re h
  rw [show x*val (x^9) T.e = η by
    calc
      _ = η*(b+z)*val (x^9) T.e := congrArg (· * val (x^9) T.e) hs
      _ = η := by rw [mul_assoc,he',mul_one]] at rη
  have rd : OnTri x (Trial.unpack T.d (D.plan 9)) (Trial.liftD T.d x) :=
    ⟨Rep.series x 9 T.d.i,Rep.series x 9 T.d.j,Rep.series x 9 T.d.k⟩
  have hd' := (rp.den rd h D.big).one h hd
  obtain ⟨rπ,rv⟩ := (rp.system_ok ru rz rw' rh ry rη h).solve h 8
  have hv := Joined_block ha hn (rπ.unit h hπ)
  exact (rp.residue rJ rd rv h D.big).unit h hr (hm.zero hd' hv)

end J2.Fourteen392.Place
