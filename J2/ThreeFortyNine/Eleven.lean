module

public import J2.ThreeFortyNine.ElevenCert
public import J2.GD.JetNonzero
public import J2.Poles.SingleMoment
public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Table
public import J2.Path.Apply

/-! # The two elevenfold conjugate poles at slope 4/3 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyNine
open Polynomial Residue Poles MomentOrder

open TwoHundred.Seven.Cert ElevenCert in
theorem eleven_test : GD.JetNonzero 23 3 2 7 11 1 4 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl three_test unit_test ElevenCert.exclude

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {z J : K} {A B W : K[X]}

private theorem pole (h : EndForm 2 3 11 3 A B z J) (hn : J ≠ 0)
    (hd : W.degree < 22) (hr : W.coeff 21 = 0) (ht : A ∣ B-W) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 18) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 t.rp (by decide : 0 < 4+1) t.jet.base
  have hv := t.jet_nonzero (m := 7) (n := 11) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 23) (by decide) (by decide) (by decide) hl hl' eleven_test
  exact hv (t.missing (p := 1) (j := 1) (d := 4) (w := 0) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl)

open scoped Classical in
private theorem terminal {f : K[X]} (h : Data 2 3 15 3 35 7 P Q R f J)
    (hz : f.rootMultiplicity z = 11)
    (hm : ∀ t, f.rootMultiplicity t ≤ 4 ∨ f.rootMultiplicity t = 11)
    (hc : (group f 11).card ≤ 2) : False := by
  have hw := RatioMoment.of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 460) (F' := 690) rfl rfl (by decide) (by decide : 0 < 1) 1
  have hq := RatioMoment.quiet_group h.toFace hw hm (i := 16) (N := 128)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 3) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  have ho : (border (P^1)).rootMultiplicity z = 22 := by
    rw [pow_one,h.first,order_pow h.monic.ne_zero,hz]
  have hv : Value (center z P) (center z Q) 22 128 16 0 := by
    simpa using (hq 16 le_rfl).at_order hw.monic ho (by decide) 0
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced
    (a := 4) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  have hh := t.endForm g path h.first h.second (h.centered z) hG (d := 1) rfl (by decide) rfl
  obtain ⟨W,hW,h₀,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) hh.da
  exact pole hh (by norm_num [h.jn]) hW (h₀.trans (zero_mul _)) hdiv

open scoped Classical in
theorem eleven (g : Routed P Q H z 2 3 80 35 80 35 5 2 15 3 11 ⟨80,5,[]⟩) : False := by
  have h := g.toBranch
  let f := GD.unitLeading (col H)
  obtain ⟨U,V,R,J,w,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨L,c,hp,hz⟩ := h.positions
  have hs := h.corners hp hz
  rw [show (Sieve.Edge.mk 80 35 5 2 15 3 11).corners 2 3 =
      [(0,[11,3,2]),(0,[11,4,1])] by decide +kernel] at hs
  have ht (t : K) (hn : t^2 ≠ a^2) : f.rootMultiplicity t ≤ 4 := by
    by_cases he : t = 0
    · subst t
      have hh := (Cover.positive_zero h).2
      obtain ⟨S,hS⟩ := w.clock
      have := hS.no_resonance 0
      unfold f; omega
    have hw := h.column_positions hp
    have hh : f.rootMultiplicity t = L.rootMultiplicity (t^2) := hw.order he
    have hu := hl t he hn
    change 2*(f.rootMultiplicity t+11) ≤ 35 at hu
    by_contra! hd
    have hm := (Opposite.masses_mem L).mpr ⟨t^2,(GD.root_mem hw.ne).mpr (by omega),hh.symm⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨_,he⟩|⟨_,he⟩ <;> rw [he] at hm <;> simp at hm <;> omega
  apply terminal w (ho a rfl)
  · intro t
    by_cases he : t^2 = a^2
    · exact Or.inr (ho _ he)
    exact Or.inl (ht _ he)
  refine (Finset.card_le_card (show group f 11 ⊆ {a,-a} from ?_)).trans
    (by simp [(neg_ne_self.mpr ha).symm])
  intro t hh
  have he := (Finset.mem_filter.mp hh).2
  have hs : t^2 = a^2 := by by_contra hn; have := ht t hn; omega
  simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hs

end J2.ThreeFortyNine
