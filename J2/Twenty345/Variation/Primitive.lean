module

public import J2.Twenty345.Variation.Read
public import J2.GD.Flux.PowerFirst
public import J2.GD.Flux.LightOrder
public import J2.Twenty345.Extremal

/-! # A polynomial primitive for the first row of the twenty-column -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors

variable (h : Input P Q R f J)
include h

theorem point (hz : f.rootMultiplicity z = 3) :
    ∃ w u c, Local P Q z w u c := by
  obtain ⟨U,V,path,g,t⟩ := (h.toData.chart hz (by decide)).forced
    (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,w,hw⟩ := moves path
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  have he := t.endForm g path h.first h.second (h.toData.centered z) hf (d := 1) rfl (by decide) rfl
  have ha : EndForm 2 3 3 2 (border (angle 6 U)) (border (angle 9 V)) (F.eval z) (2*J) := by
    simpa [initialCol,angle] using he
  have hd : X^5 ∣ derivative (border (center z P)) := by
    rw [border_center,h.first,hf,pow_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      mul_pow,← pow_mul,derivative_mul,derivative_pow]
    refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  have hj : localJac 10 15 U V = MvPolynomial.C J*x K^21 :=
    path.keep (h.toData.centered z)
  obtain ⟨b,c,hb⟩ := local_read t hj h.jn ha hF w path.border_eq.1 hw hd
  exact ⟨b,u,c,hb⟩

theorem small : FirstOrder f (coeffX P 1) 2 := by
  intro z
  by_cases hz : f.rootMultiplicity z = 3
  · obtain ⟨_,_,_,hh⟩ := point h hz
    rw [hz]
    obtain ⟨T,hT⟩ := hh.small
    refine ⟨T.comp (X-C z),?_⟩
    have hw := congrArg (fun g : K[X] => g.comp (X-C z)) hT
    rw [center_first,mul_comp,X_comp,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,
      comp_X,mul_comp,pow_comp,X_comp] at hw
    exact hw
  have hm : f.rootMultiplicity z ≠ 2 := by
    intro he
    have hg := (mem_group (by decide : 0 < 2)).mpr he
    rw [Finset.card_eq_zero.mp h.profile.2] at hg
    exact Finset.notMem_empty _ hg
  have hn : border P ≠ 0 := by rw [h.first];exact pow_ne_zero _ h.monic.ne_zero
  have ho : (border P).rootMultiplicity z = 2*f.rootMultiplicity z := by
    rw [h.first,order_pow h.monic.ne_zero]
  rw [← ho]
  exact light_first (E := 10) (F := 15) hn (by decide : 0 < 4)
    (by rw [ho]; have := h.upper z; omega) h.equation h.jn

theorem primitive :
    ∃ W : K[X], 5*coeffX P 1 = 2*f*(5*f*derivative W-3*derivative f*W) := by
  obtain ⟨U,hu⟩ := power_first (E := 10) (F := 15) (d := 1) (l := 21) (m := 3)
    (by decide) (by decide : 0 < 2) (by decide) (by decide) (by decide)
    h.monic.ne_zero h.first (small h) h.jn h.equation
  refine ⟨5*U,?_⟩
  rw [hu]
  norm_num [derivative_mul]
  ring

end J2.Twenty345.Variation
