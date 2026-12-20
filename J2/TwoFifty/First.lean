module

public import J2.TwoFifty.Positions
public import J2.GD.Triple25
public import J2.GD.Double35.End
public import J2.Poles.Angle
public import J2.Cover.Full

/-! # First residue obstruction at the two triple orbits of the double cover -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {z J v : K} {L f F : Polynomial K}

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 2 5 5 3 15 7 P Q R f J

theorem triple_value (g : Face 2 5 5 3 15 P Q f J) (ht : f.rootMultiplicity z = 3)
    (hF : f = (X-C z)^3*F) (hx : Value (center z P) (center z Q) 6 120 16 v) :
    20*F.eval z*v^2 = -9*J := by
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (g.chart ht (by decide)).contribution
    g.first g.second (g.centered z) (a := 8) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hx
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
  exact GD.triple25 he g.jn hd hr hdiv

theorem local_value (g : Input P Q R f J) (ht : f.rootMultiplicity z = 3)
    (hF : f = (X-C z)^3*F) (hx : Value (center z P) (center z Q) 6 120 16 v) :
    20*F.eval z*v^2 = -9*J := by
  exact triple_value g.toFace ht hF hx

theorem two_triples_general {r s i : ℕ} {c : K} (g : Face r s 5 3 15 P Q f J)
    (hU : Cover.Character 5 2 (r*5) P) (hV : Cover.Character 5 2 (s*5) Q)
    (h : Orbits f L 2 1) (hm : Opposite.masses L = [3,3,1]) (hl : L.Monic)
    (hz : AtIndex P Q (r*15) 120 i 0) (hr : 0 < r) (hi : i+2*(r*5) < 120)
    (hmod : r*5+i ≡ s*5+5 [MOD 2])
    (hquiet : ((↑(r*5:ℕ):ℤ)+i-↑(s*5:ℕ))*r < ↑(r*5:ℕ)) (hc' : c ≠ 0)
    (law : ∀ z F v, f.rootMultiplicity z = 3 → f = (X-C z)^3*F →
      Value (center z P) (center z Q) (r*3) 120 i v → F.eval z*v^2 = c) : False := by
  obtain ⟨T,W,hW,he'⟩ := hz
  have hT := hW.border_of_degree (by omega) (g.monic.pow r) (by rw [natDegree_pow,g.degree])
    one_ne_zero (by rw [map_one,one_mul,g.first])
  obtain ⟨a,b,ha,hb,hn,h₁,h₂,hs⟩ := samples h hm
  obtain ⟨x,hx⟩ := split h hm hl hn h₁ h₂
  have ho (z : K) (hz : z^2 = a^2 ∨ z^2 = b^2) : f.rootMultiplicity z = 3 := by
    have hu : z ≠ 0 := by rintro rfl; simp [(pow_ne_zero 2 ha).symm,(pow_ne_zero 2 hb).symm] at hz
    rw [h.order hu]
    rcases hz with hz|hz
    · rwa [hz]
    rwa [hz]
  have hh (z : K) (hz : z ∈ [a,-a,b,-b]) : f.rootMultiplicity z = 3 := by
    apply ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  obtain ⟨w,he,hw⟩ := hW.gather (r := r) (m := 15)
    hT g.monic g.degree ((rootMultiplicity_pos g.monic.ne_zero).mp
      (by rw [h.order_zero]; decide)) hr (by omega : i < 120)
    (GD.Double35.nodup ha hb hn) (by intro z hz; rw [hh z hz]; decide) (by
      intro z hz hl
      have ht : f.rootMultiplicity z ≤ 1 := by
        apply hs z <;> intro he <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h' <;>
          exact hl (by simp [h'])
      rw [show f.rootMultiplicity z = 1 by omega]
      rintro v ⟨_,_,hres,hq,hv⟩
      by_contra h'
      apply hquiet.not_ge
      simpa only [Nat.mul_one] using hres.weight (by omega) hq hi
        (hv.trans_ne h') (g.source.centered z) (by push_cast; omega))
  have hv (z : K) (hz : z ∈ [a,-a,b,-b]) :
      Value (center z P) (center z Q) (r*3) 120 i (w z) := by
    simpa only [hh z hz] using hw z hz
  have hp (z : K) (hne : z ≠ 0) (h₁ : z ∈ [a,-a,b,-b]) (h₂ : -z ∈ [a,-a,b,-b]) :
      w z = w (-z) :=
    Cover.agree hU hV (by decide) (a := 1) (by decide) hmod
      (by omega) (by omega) hne (neg_sq z) (hv z h₁) (hv _ h₂)
  rw [he'] at he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ← hp a ha (by simp) (by simp),← hp b hb (by simp) (by simp)] at he
  have hc : w b = -w a := by linear_combination he/2
  obtain ⟨A,hA,hA'⟩ := leading a b x
  obtain ⟨B,hB,hB'⟩ := leading b a x
  have va := law a A (w a) (hh a (by simp)) (hx.trans hA) (hv a (by simp))
  rw [mul_comm (GD.Double35.pair a)] at hx
  have vb := law b B (w b) (hh b (by simp)) (hx.trans hB) (hv b (by simp))
  rw [hc,neg_sq] at vb
  have hw' : w a ≠ 0 := by intro h'; simp [h',hc'.symm] at va
  obtain ⟨S,hS⟩ := g.clock
  rw [mul_comm (GD.Double35.pair b)] at hx
  apply unequal hS hx hn ho hs
  rw [← hA',← hB']
  exact mul_right_cancel₀ (pow_ne_zero 2 hw') (va.trans vb.symm)

theorem two_triples_at (g : Face 2 5 5 3 15 P Q f J) (hU : Cover.Character 5 2 10 P)
    (hV : Cover.Character 5 2 25 Q) (h : Orbits f L 2 1)
    (hm : Opposite.masses L = [3,3,1]) (hl : L.Monic)
    (hz : AtIndex P Q 30 120 16 0) : False := by
  refine two_triples_general g hU hV h hm hl hz (by decide) (by decide) (by decide)
    (by decide) (c := -9*J/20) (by simp [g.jn]) ?_
  intro z F v ht hF hx
  linear_combination (triple_value g ht hF hx)/20

theorem two_triples (g : Input P Q R f J) (hU : Cover.Character 5 2 10 P)
    (hV : Cover.Character 5 2 25 Q) (h : Orbits f L 2 1)
    (hm : Opposite.masses L = [3,3,1]) (hl : L.Monic) : False := by
  apply two_triples_at g.toFace hU hV h hm hl
  exact ⟨_,_,g.table.forward 120,g.vanish (i := 16) (E := 200) (F := 500) (u := 306)
    (by decide) rfl rfl (by decide) rfl (by decide)⟩

theorem first (h : Branch P Q H z 50 2 5 35 15 5 2 5 3 3) : False := by
  obtain ⟨U,V,R,J,g,hU,hV⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨L,κ,hp,hz⟩ := h.positions
  have hc := h.corners hp hz
  rw [show (Sieve.Edge.mk 35 15 5 2 5 3 3).corners 2 5 = [(0,[3,3,1])]
    by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ho := h.column_positions hp
  have hd := Opposite.masses_total L
  rw [hc.2] at hd
  rw [← hd] at ho
  exact two_triples g hU hV ho hc.2 hp.monic

end J2.TwoFifty
