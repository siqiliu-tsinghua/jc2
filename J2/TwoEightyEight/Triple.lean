module

public import J2.Path.RowSite
public import J2.TwoEightyEight.Table
public import J2.Residue.RowPoles
public import J2.Residue.OrbitPiece
public import J2.TwoEightyEight.Eight

/-! # Two centres each containing an orbit of three triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem triple (h : Poles.Face 2 3 8 5 16 P Q f J)
    (hz : f.rootMultiplicity z = 3) (hv : Vanishes (center z P) (center z Q) 6 48 10) :
    False := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,T,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    (a := 5) (b := 2) (d := 1) h.first h.second (h.centered z)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  have hh := he.triple hn (by norm_num [h.jn]) hd hr ht
  norm_num [h.jn] at hh

/-- The order at each of the three conjugate points is 5/2.
Their joint residue appears at index 10. -/
theorem triple_pole {d : ℕ} (h : Branch P Q H z d 2 3 40 16 8 3 8 5 3)
    (hp : Top (axis 1) P 32) (hr : Fraction P Q 32 W R) (hd : W*slice P 32 ≠ 0) :
    slice R 31 ≠ 0 ∧ (W*slice P 32).rootMultiplicity 0 ≤ (slice R 31).rootMultiplicity 0+2 := by
  obtain ⟨U,V,T,S,J,g,hw,hT,hU,hV,hx⟩ := h.orbit_piece hp (by decide) (e := 16)
    rfl (N := 48) (by decide) hr
  obtain ⟨a,ha,h₁,h₂⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := h₁ a rfl
  have hl (w : K) (hw : 0 < (GD.unitLeading (col H)).rootMultiplicity w)
      (hn : w^3 ≠ a^3) : (GD.unitLeading (col H)).rootMultiplicity w = 1 := by
    by_cases hz : w = 0
    · subst w; omega
    have := h₂ w hz hn
    by_contra hh
    have h3 := g.chart (z := w) (k := 2) (by omega) (by decide)
    exact absurd (h3.survives le_rfl) (by decide +kernel)
  have h₃ : X^10 ∣ slice S 31 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    by_contra hn
    obtain ⟨w,k,B,Y,hk,_,hz,hy,hb,he⟩ := hw.pole (by decide) (by omega : i < 48) hn
    rw [g.first,order_pow g.monic.ne_zero] at hz
    by_cases ho : w^3 = a^3
    · have hm := h₁ _ ho
      rw [hm] at hz
      subst k
      obtain ⟨_,_,path,_,t⟩ := (g.chart hm (by decide)).forced
        (by decide +kernel) (by decide : Nat.Coprime 5 2) (by decide)
      have hv : Value (center w U) (center w V) 6 48 i (entry Y i 5) := ⟨_,_,hy,hb,rfl⟩
      exact he ((hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
        (by omega) (by decide))
    rw [hl _ (by omega) ho] at hz
    subst k
    have := hy.weight (by decide) hb (by omega : i+2*(2*8) < 48) he
      (g.source.centered w) (by decide)
    omega
  have h₄ : (slice S 31).coeff 10 ≠ 0 := by
    rw [slice_coeff]
    intro he
    apply triple g ht
    refine Cover.orbit_zero hw (hT.trans g.first) g.monic g.degree
      ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
      (a := 2) (by decide) (by decide) (by decide) (by decide) ha ht h₁ ?_ he
    intro w hw hn
    rw [hl _ hw hn]
    rintro v ⟨_,_,hy,hb,hv⟩
    by_contra hh
    exact absurd (hy.weight (by decide) hb (by decide : 10+2*(2*8) < 48)
      (hv.trans_ne hh) (g.source.centered w) (by decide)) (by decide)
  obtain ⟨hn,hg⟩ := hx.ramified_order (by decide) hd (by decide : 10 < 48) h₃ h₄
  exact ⟨hn,by norm_num at hg; omega⟩

theorem ninth (g : Routed P Q H z 2 3 80 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩) : False := by
  have hs : rowSites (afterNine 288 293) 2 3 80 16 40 =
      [(⟨40,16,8,3,8,5,3⟩, ⟨40,8,[]⟩)] := by
    rw [to293]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 5*16 ≤ 80) (by decide : 21+80 < 21*5)
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 288) (hi := 293) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨hn,hx⟩ := triple_pole q.toBranch hp hr hd
  rw [← he]
  change slice R 31 ≠ 0 ∧ 21*(W*slice _ 32).rootMultiplicity 0 ≤
    21*((slice R 31).rootMultiplicity 0+1)+40
  exact ⟨hn,by omega⟩

end J2.TwoEightyEight
