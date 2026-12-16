module

public import J2.NineTwelve.Weight

/-! # The forced tangent on the sevenfold cover from a vanishing weighted residue -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]
open DoubleRim

theorem twelve (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity b = 12)
    (hb : b ≠ 0) (h₃ : f.rootMultiplicity t = 3) (hi : Index 2 3 12 57 P Q f i)
    (hv : Value (center b P) (center b Q) 24 180 13 w) :
    ∃ v q : K, Sample P Q b v q ∧ q ≠ 0 ∧ 8*q^2 = -w*(3*J) ∧
      ∀ u l, Value (center b P) (center b (curve b u l*Q)) 24 180 14 0 → v = l := by
  obtain ⟨_,U,V,H,L,path,hg,tie,hc,s,h₀,ho,hl'⟩ := force h hz h₃ hi
  obtain ⟨rfl,rfl⟩ := Sixfold.same path tie (by decide)
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized tie
  obtain ⟨d,hδ,hf⟩ := CoupledNines.one_orbit hm ho hl'
  obtain ⟨M,hM,hn⟩ := order_factor h.monic.ne_zero b
  rw [hz] at hM
  have hJ := inward_source tie.first tie.second (path.keep (h.centered b))
  norm_num at hJ
  rw [← map_mul] at hJ
  have hp' := CoupledNines.head_power tie.first tie.bp hm hd
    (u := M.eval b) (by rw [path.border_eq.1]; exact centered_top h.first hM) hp
  have hq' := CoupledNines.head_power tie.second tie.bp hm hd
    (u := M.eval b) (by rw [path.border_eq.2]; exact centered_top h.second hM) hq
  let A := focus 5 7 24 (center b P)
  let B := focus 5 7 36 (center b Q)
  have hj : Source A B 48 72 16 := ⟨7*J,hJ⟩
  have select {G : Plane K} {i : ℕ} {y : K} (hi : i ≤ 28)
      (hv : AtIndex A (G*B) 24 150 i y) :
      Value (center 0 A) (center 0 (G*B)) 10 150 i y := by
    obtain ⟨U,V,hr,rfl⟩ := hv
    obtain ⟨l,hl,he⟩ := hp
    have hm' := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) hl he
    have hn' := s.col_ne tie.bp
    refine hr.select_power (by rw [hm',order_pow hm.ne_zero,GD.unit_order hn',h₀])
      (by decide) (by decide) (by omega) (hj.multiple G) ?_
    intro x hx hpos
    have hs := (s.column_gaps tie.coprime).mass hn' hx
    rw [h₀,s.degree tie.bp] at hs
    rw [hm',order_pow hm.ne_zero,GD.unit_order hn'] at hpos ⊢
    rw [show (col H).rootMultiplicity x = 1 by omega]
    constructor <;> omega
  have hh : Chart (center 0 A) (center 0 B) 2 3 24 16 5 :=
    hg.child tie hc s 0 h₀ (by decide)
  obtain ⟨U,V,path',hg',tie'⟩ := hh.forced (a := 13) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨v,rfl,rfl⟩ := one_shift hh ((grid_one _).zero_child tie.first) path' tie'
  have hs : localJac 48 72 (center 0 A) (center 0 B) =
      MvPolynomial.C (7*J)*J2.x K^104 := by
    simp only [center,map_zero,add_zero,subst_id]
    exact hJ
  rw [hf] at hp' hq'
  have he : C (M.eval b)*(X^5*(X^7+C d)) = (X-C 0)^5*(C (M.eval b)*(X^7+C d)) := by
    rw [map_zero,sub_zero]; ring
  have form := tie'.endForm (d := 7) hg' path' hp' hq' hs he
    (by decide) (by decide) (by decide)
  norm_num at form
  rw [show 3*(7*J)/7 = 3*J by ring] at form
  have h₁ := hv.next (by decide) tie.ap tie.bp tie.first tie.second
    (j := 26) (M := 150) (by decide) (by decide)
  have ho := select (G := 1) (i := 26) (y := w) (by decide) (by rw [one_mul];exact h₁)
  rw [one_mul] at ho
  obtain ⟨T,hT,hT',hdiv⟩ := (ho.shifts (by decide) path').leading (by decide)
    tie'.ap tie'.bp tie'.first tie'.second (by decide) (by decide) form.da
  obtain ⟨hn',hl⟩ := five_test form h.jn hT hT' hdiv
  refine ⟨v,_,DoubleRim.sample (k := 7) (by decide)
    (twelve_window (m := 24) (n := 10) b v tie.first tie'.first)
    (twelve_window (m := 36) (n := 15) b v tie.second tie'.second),hn',hl,?_⟩
  intro u l hL
  rw [map_mul] at hL
  have h₂ := weighted hL (by decide) tie.ap tie.bp tie.first tie.second (large_factor _ _ _)
    (j := 28) (M := 150) (by decide) (by decide)
  have hw := (select le_rfl h₂).shift (by decide) (by decide : 0 < 2) v
  rw [map_mul,map_mul] at hw
  obtain ⟨G,hG,he'⟩ := large_delay b u v l
  have h₃ := weighted hw (by decide) tie'.ap tie'.bp tie'.first tie'.second hG
    (j := 0) (M := 1) (by decide) (by decide)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (compulsory form h.jn he' h₃)).resolve_left hb)

end J2.NineTwelve
