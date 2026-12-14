module

public import J2.GD.Five45
public import J2.TwoFifty.Powers

/-! # Two independent root jets rule out the octuple corner of type 4 to 5 -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H S T : Plane K}
    {f : Polynomial K} {J w : K}

theorem OctupleFace.conflict (o : OctupleFace P Q f J)
    (h₄ : x K^35 ∣ P-S^4) (h₂ : x K^52 ∣ P-T^2) : False := by
  have h := o.face
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [o.zero] at hF
  obtain ⟨U,V,path,g,t⟩ := (h.chart o.zero (by decide)).forced (a := 17) (b := 4)
    (by decide +kernel) (by decide) rfl
  have hl := t.endForm g path h.first h.second (h.centered 0) hF (d := 3) rfl (by decide) rfl
  obtain ⟨f,g',hh⟩ := hl.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 11) rfl
  obtain ⟨A,hA⟩ := path.power h₄
  obtain ⟨B,hB⟩ := path.power h₂
  obtain ⟨l,hl,hl'⟩ := GD.root_approximation hh.small g.first t.first t.coprime t.ap t.bp
    (by decide) (by decide) hh.unit (d := 2) (by decide) (by decide) (by decide) hA
  have hs : GD.Reflected 4 (2*10) (initialCol U 17 4 (2*10)) (((F.eval 0)^2)^2) f := by
    rw [← pow_mul]
    exact hh.small
  obtain ⟨u,hu,hu'⟩ := GD.root_approximation hs g.first t.first t.coprime t.ap t.bp
    (by decide) (by decide) (pow_ne_zero 2 hh.unit) (d := 3) (by decide) (by decide)
      (by decide) hB
  have df := hh.small.low
  have dg := hh.large.low
  obtain ⟨c,hc,he⟩ := hh.bracket
  have hd := GD.theta_le 5 4 f g'
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hd
  exact GD.five45 hh.jet (by omega) (by omega) (by omega) hl.value
    (GD.fourth_prefix hl hu (by omega) (by omega))

theorem Eight.exclude (e : Eight P Q R f J w) : False := by
  obtain ⟨H,o⟩ := octuple_split (e.toData.chart e.heavy (by decide))
  obtain ⟨a,b,J,_,_,hf⟩ := o.scale
  obtain ⟨_,h₄⟩ := e.fourth o
  obtain ⟨_,h₂⟩ := e.square o
  obtain ⟨_,h₄'⟩ := Approx.scale h₄ (by decide) a
  obtain ⟨_,h₂'⟩ := Approx.scale h₂ (by decide) a
  exact hf.conflict h₄' h₂'

theorem sixth (b : Branch P Q H w 50 4 5 40 10 5 1 10 4 8) : False := by
  obtain ⟨P,Q,R,f,J,w,h,hw,h₀,h₈⟩ := octuple (Or.inr rfl) b
  obtain ⟨H,o⟩ := octuple_split (h.chart h₈ (by decide))
  obtain ⟨P,Q,R,h,hl⟩ := sharpen h h₈ (by decide) (by decide) (by
    intro z hz
    have := Cover.two_orders h.monic.ne_zero hz
    rw [h.degree,h₈] at this
    omega) o.nonzero
  exact (show Eight P Q R f J w from ⟨h,hw,h₀,h₈,hl⟩).exclude

end J2.TwoFifty
