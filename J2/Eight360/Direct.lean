module

public import J2.Eight360.Voices
public import J2.Eight351.Together
public import J2.Eight351.Box

/-! # The direct slope-three side with a remaining horizontal mass of three -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Minors Octuple
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {c : K}
variable [CharZero K] [IsAlgClosed K]

theorem Input.pair (t : Input P Q) (hf : Face 2 3 3 2 30 (left P) (right Q) f J) (hne : z ≠ w)
    (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ x, x ≠ z → x ≠ w → f.rootMultiplicity x ≤ 1) : False := by
  have p : Pair (left P) (right Q) 60 z w := by
    refine ⟨by decide,hne,?_,?_,?_,hf.source⟩
    · rw [hf.first,order_pow hf.monic.ne_zero,hz]
    · rw [hf.first,order_pow hf.monic.ne_zero,hw]
    intro x h₁ h₂
    rw [hf.first,order_pow hf.monic.ne_zero]
    have := hr x h₁ h₂
    omega
  obtain ⟨μ,h₁⟩ := local_block hf hz hne
  obtain ⟨ν,h₂⟩ := local_block hf hw hne.symm
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (Q := Q) t.first (by decide) t.top 7
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin t.first (by decide) t.upper t.upper' (unit hf) hd
    (h := 8) (n := 30) (l := 32) (by decide) (fun g e => p.full h₁ h₂ g e)
  have hv := ht.budget t.keller t.first (by decide) hd (by decide) hn
    (k := 3) t.degree (by decide) t.infinity (by decide)
    (fun x hx => (t.light hx).trans_lt (by decide)) (n := 184) (by omega)
  exact (by decide : ¬ (8*8*174 ≤ 184*60)) ((Nat.mul_le_mul_left _ t.heavy).trans hv)

theorem Input.triple (t : Input P Q) (hf : Face 2 3 3 2 30 (left P) (right Q) f J)
    (s : Trio f z w u) : False := by
  have hr : Reach (atInfinity 240 P) (atInfinity 360 Q) (left P) (right Q) z w u := by
    intro a b c ha hb hc h hh hh' hn
    apply t.tight hh hh' t.upper t.upper' (unit hf)
      (n := 30) (l := 3*h+0*h*(h-1)) _ (by norm_num; ring)
    apply leading_of hh hh' hn
    intro B L g he i hi
    obtain ⟨R,hR,hL⟩ := g i hi
    rw [zero_mul,add_zero]
    apply at_of
    intro k hk
    rw [← hL,slice_coeff]
    exact marked hf s ha hb hc hR hk he
  obtain ⟨p,hp,h₁,h₂⟩ := t.box (hr.joint hf s (Eight351.voices hf s))
  exact Eight351.exclude_box (hf.move hp) s h₁ h₂

omit [IsAlgClosed K] in
private theorem classify {L : K[X]} (hf : f ≠ 0)
    (ho : Orbits f L 1 k) (hz : f.rootMultiplicity 0 = 1)
    (hc : Opposite.masses L = [8,8,1,1,1,1,1,1,1,1,1,1,1,1,1] ∨
      Opposite.masses L = [8,8,8,1,1,1,1,1])
    (two : ∀ {z w}, z ≠ w → f.rootMultiplicity z = 8 → f.rootMultiplicity w = 8 →
      (∀ t, t ≠ z → t ≠ w → f.rootMultiplicity t ≤ 1) → False)
    (three : ∀ {z w u}, Trio f z w u → False) : False := by
  classical
  let S := L.roots.toFinset.filter fun t => L.rootMultiplicity t = 8
  have hm : S.card = 2 ∨ S.card = 3 := by
    rw [show S.card = ((Opposite.masses L).map fun n => if n = 8 then 1 else 0).sum by
      rw [Opposite.masses_sum,Finset.card_filter]]
    rcases hc with hc|hc <;> rw [hc] <;> decide
  have hd (t : K) (ht : t ∈ S) : t ≠ 0 ∧ f.rootMultiplicity t = 8 := by
    have h₈ := (Finset.mem_filter.mp ht).2
    have hn : t ≠ 0 := by
      rintro rfl
      rw [rootMultiplicity_eq_zero (show ¬ L.IsRoot 0 from ho.nz)] at h₈
      omega
    exact ⟨hn,by rw [ho.order hn,pow_one,h₈]⟩
  have hl (t : K) (ht : t ∉ S) : f.rootMultiplicity t ≤ 1 := by
    by_cases hn : t = 0
    · subst t; omega
    rw [ho.order hn,pow_one]
    by_contra! hh
    have hr := (GD.root_mem ho.ne).mpr (show 0 < L.rootMultiplicity t by omega)
    have hm := (Opposite.masses_mem L).mpr ⟨t,hr,rfl⟩
    apply ht
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    rcases hc with hc|hc <;> simp [hc] at hm <;> omega
  rcases hm with ht|ht
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp ht
    exact two hab (hd a (by simp [he])).2 (hd b (by simp [he])).2
      (fun t ha hb => hl t (by simp [he,ha,hb]))
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp ht
  have ha := (hd a (by simp [he])).1
  have hb := (hd b (by simp [he])).1
  have hc := (hd c (by simp [he])).1
  refine three (z := a) (w := b) (u := c) ⟨?_,?_,?_,?_⟩
  · exact (rootMultiplicity_pos hf).mp (by omega)
  · simp [hab,hac,hbc,Ne.symm ha,Ne.symm hb,Ne.symm hc]
  · exact fun t ht => (hd t (by simpa [he] using ht)).2
  exact fun t ht => hl t (by simpa [he] using ht)


theorem track108 (g : Routed P Q H z 2 3 90 30 87 30 3 1 3 2 8
    ⟨87,3,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have t := input g.centered (by decide) g.leading_left.bound g.leading_right.bound ha hb
  have he : Face 2 3 3 2 30 (left (MvPolynomial.C a*P)) (right (MvPolynomial.C b*Q))
      (GD.unitLeading (col H)) J := by
    have hw : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
    unfold left right
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact hf
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 87 30 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1,1,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  exact classify he.monic.ne_zero (h.column_positions ho) (by omega)
    (hc.imp And.right And.right) (t.pair he) (t.triple he)

end J2.Eight360
