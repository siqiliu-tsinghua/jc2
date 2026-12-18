module

public import J2.Twenty345.FourPhase

/-! # The light sites share one residue, distinct from the five triples -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}
variable {w : ResidueField A} {j : ℕ}

structure Centers (s : Finset ι) (x : ι → A) (m : ι → ℕ) (z w : ResidueField A)
    (j : ℕ) : Prop where
  ne : z ≠ w
  left : Shape (fibre s (red x) z) m 5 0 0 0
  right : Shape (fibre s (red x) w) m 0 j (5-2*j) 0
  bound : j ≤ 2
  total : Five s m
  count : num s m 2 = j
  upper : ∀ i ∈ s, m i ≤ 3

theorem centers (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hs : Five s m)
    (ht : t = fibre s (red x) z) (hf : Shape t m 5 0 0 0) :
    ∃ w, Centers s x m z w (num s m 2) := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have he : (∑ i ∈ s \ t, m i) = 5 := by
    have := Finset.sum_sdiff ht' (f := m)
    rw [hs.total,shape_total hf] at this
    omega
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ i ∈ s \ t, m i) ≠ 0)
  let w := red x i
  have hw : z ≠ w := fun hx => (Finset.mem_sdiff.mp hi).2
    (ht.symm ▸ mem_fibre.mpr ⟨(Finset.mem_sdiff.mp hi).1,hx.symm⟩)
  let q := fibre s (red x) w
  have hq : q ⊆ s \ t := other_subset hw ht
  have hq' : i ∈ q := mem_fibre.mpr ⟨(Finset.mem_sdiff.mp hi).1,rfl⟩
  have h₁ := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _) hq'
  have h₂ := Finset.sum_le_sum_of_subset (f := m) hq
  have h₃ : 5 ∣ ∑ j ∈ q, m j := h.mass (h.five_nonunit l hs hb) rfl
  have hℓ := hs.light h.upper
  have hh (k : ℕ) (hk : 0 < k) := same_mass (m := m) hq (by omega) hk
  have hd := num_sdiff m ht' 2
  have hn := num_sdiff m ht' 3
  have hl := num_sdiff m ht' 1
  rw [← hh 2 (by decide),hf.doubles] at hd
  rw [← hh 3 (by decide),hf.triples,hs.triples] at hn
  rw [← hh 1 (by decide),hf.singles] at hl
  have hx : ∀ i ∈ q, m i ≤ 3 := fun i hi => h.upper i (mem_fibre.mp hi).1
  have := counts hx
  have hg := h.extra_alone hu (t := q) (z := w) rfl (by omega)
  have hp : Shape q m 0 (num s m 2) (5-2*num s m 2) 0 :=
    ⟨hx,by omega,by omega,by omega,hg⟩
  exact ⟨w,hw,ht ▸ hf,hp,by omega,hs,rfl,h.upper⟩

theorem select (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hs : Five s m) :
    ∃ t ⊆ s, ∃ y : ι → A, ∃ v E z w, Patch t y m v ∧ Law t y m E ∧
      Centers t y m z w (num s m 2) ∧ E.natDegree = B.natDegree ∧ v ∣ 5 ∧
      (t = s ∨ num t m 0 = 0) := by
  induction s using Finset.strongInductionOn generalizing x u B with
  | _ s ih =>
    have hx := hs.total
    have he := hs.triples
    obtain ⟨z,hz⟩ := h.dense l hb hu (h.five_nonunit l hs hb) hx.le he.le (by omega)
    let t := fibre s (red x) z
    have ht : t ⊆ s := fibre_sub _ _ _
    change Shape t m 4 0 3 0 ∨ Shape t m 5 0 0 0 ∨ Five t m ∧ num t m 0 = 0 at hz
    rcases hz with hz|hz|⟨hz,hg⟩
    · exact (h.no_four l hb hu hs (t := t) (z := z) rfl hz).elim
    · obtain ⟨w,hw⟩ := centers h l hb hu hs (t := t) (z := z) rfl hz
      exact ⟨s,Finset.Subset.refl _,x,u,B,z,w,h,l,hw,rfl,hu,.inl rfl⟩
    have hc := hz.triples
    have hh : t.card < s.card := h.spread.small z
    obtain ⟨y,a,d,v,f,hv,p⟩ := h.down (t := t) (z := z) rfl
      (by have := Finset.card_le_card (fibre_sub t m 3); unfold num at hc;omega)
    obtain ⟨r,E,g,l'⟩ := l.down (t := t) (z := z) rfl f (by omega)
    have hd : v ∣ 5 := (dvd_trans (show v ∣ u by rw [hv];exact dvd_mul_left _ _) hu)
    obtain ⟨q,hq,y',v',E',z',w',p',l'',hw',he',hd',_⟩ :=
      ih t ⟨ht,fun e => hh.not_ge (Finset.card_le_card e)⟩ p l' ((g.degree f.ne).le.trans hb) hd hz
    rw [same_mass ht (hz.total.trans hx.symm) (by decide : 0 < 2)] at hw'
    exact ⟨q,hq.trans ht,y',v',E',z',w',p',l'',hw',he'.trans (g.degree f.ne),hd',
      .inr (by have := num_sub m hq 0;omega)⟩

end J2.Twenty345.Five
