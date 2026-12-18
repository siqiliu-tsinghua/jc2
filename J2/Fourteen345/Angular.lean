module

public import J2.Fourteen345.Variation
public import J2.Fourteen.Stem
public import J2.Fourteen23.Translation
public import J2.GD.Jet.Amplitude
public import J2.PowerTrace.Budget
public import J2.Poles.WeightValue

/-! # Angular residues at indices three, four and five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {A B f g F : K[X]} {J u w c v : K}
    {i j d : ℕ}

structure Site (P Q : Plane K) (f g : K[X]) (u J w c : K) : Prop where
  tie : Tie P Q 4 5 14 1 5
  form : GD.Terminal 4 5 14 5 25 (border (focus 1 5 56 P)) (border (focus 1 5 70 Q)) f g u J
  ne : w ≠ 0
  motion : Move (border (focus 1 5 56 P)) (border (focus 1 5 70 Q))
    (coeffX (focus 1 5 56 P) 1) (coeffX (focus 1 5 70 Q) 1) w c

theorem site_of_degree {m : ℕ} (h : Face 4 5 3 2 m P Q F J) (hz : F.rootMultiplicity 0 = 14)
    (hm : m = 15 ∨ m = 18) :
    ∃ f g u w c, Site P Q f g u (5*J) w c := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,path,g,t⟩ := hc.forced (a := 1) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at hG
  have hh := t.endForm g path h.first h.second (h.centered 0) hG (d := 1) rfl (by decide) rfl
  simp only [center,map_zero,add_zero,subst_id] at t hh
  norm_num at hh
  have hn : 5*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  have hj : localJac 4 5 (focus 1 5 56 P) (focus 1 5 70 Q) = x K^0*vertical (C (5*J)) := by
    have hs := inward_source t.first t.second h.equation
    norm_num [focus] at hs ⊢
    exact hs
  obtain ⟨w,c,hw,hm⟩ := variation t (top hm h hz) hh hn hj
  obtain ⟨f,g,ht⟩ := hh.compress (q := 25) hn (by decide) (by decide) (by decide) rfl
  exact ⟨f,g,_,w,c,t,ht,hw,hm⟩

theorem site (h : Face 4 5 3 2 18 P Q F J) (hz : F.rootMultiplicity 0 = 14) :
    ∃ f g u w c, Site P Q f g u (5*J) w c := site_of_degree h hz (.inr rfl)

namespace Site
variable (s : Site P Q f g u J w c)
include s

theorem nonzero (hd : d = 3 ∨ d = 5) (he : 56+5*d = j+70+1)
    (hv : Amplitude (border (focus 1 5 56 P)) (X^j*border (focus 1 5 70 Q)) v) : v ≠ 0 := by
  obtain ⟨a,ha,heq⟩ := s.form.bracket
  have h₁ := s.form.small.low
  have h₂ := s.form.large.low
  have h : Fourteen.Angle f g a := ⟨s.form.small.base,s.form.large.base,by omega,by omega,ha,heq⟩
  obtain ⟨l,hl⟩ := GD.jet_exists (f := f) 1 (d+1) (by decide : 0 < 4) s.form.jet.base
  have ht := s.form.amplitude (w := j) (p := 1) (j := 1) (d := d)
    (by decide) (by omega) (by omega) rfl he (z := v) (by simpa only [pow_one] using hv) hl
  rw [ht]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (pow_ne_zero _ s.form.unit))
    (pow_ne_zero _ (pow_ne_zero _ s.form.unit))) (h.nonzero hl (by omega) hd)

omit [CharZero K] [IsAlgClosed K] in
theorem leading (hi : 5*i = 15+j) (hj : j ≤ 9)
    (hv : Value P (y K^j*Q) 56 128 i v) :
    Amplitude (border (focus 1 5 56 P)) (X^j*border (focus 1 5 70 Q)) v := by
  have t := s.tie
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 1 5 j
  obtain ⟨hb,hd⟩ := hy.initial_mul t.second
  obtain ⟨T,hT,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) s.form.da
  rw [hd,he] at hdiv
  exact Amplitude.of_lead s.form.da (by decide) hT hr hdiv

omit [IsAlgClosed K] in
theorem next_zero (hi : 5*i = 16+j) (hj : j ≤ 9)
    (hv : Value P (y K^j*Q) 56 128 i 0)
    (ha : Amplitude (border (focus 1 5 56 P)) (X^(j+1)*border (focus 1 5 70 Q)) v) :
    v = 0 := by
  have t := s.tie
  rw [← pow_one Q] at hv
  have ht := hv.next (by decide) t.ap t.bp t.first (t.second.ypow_mul j 1)
    (j := 1) (M := 3) (by omega) (by omega)
  change AtIndex (focus 1 5 56 P) (focus 1 5 (j+1*70) (y K^j*Q^1)) 56 3 1 0 at ht
  rw [t.second.focus_ypow_mul,pow_one,← vertical_X,← map_pow] at ht
  have hu := ht.amplitude (by decide) (by decide) s.form.da (.inl rfl) (by intro; contradiction)
  rw [coeffX_vertical_mul,map_mul,border_vertical] at hu
  have he := s.motion.read (by rw [s.form.da]; decide) ha hu
  have hn : -(4*(j:K)+9)*w ≠ 0 := by
    apply mul_ne_zero _ s.ne
    apply neg_ne_zero.mpr
    exact_mod_cast (by omega : 4*j+9 ≠ 0)
  exact (mul_eq_zero.mp (he.symm.trans (mul_zero _))).resolve_left hn

end Site
end J2.Fourteen345
