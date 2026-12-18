module

public import J2.Twenty345.FiveSquare
public import J2.Twenty345.Content

/-! # Incompatible pairs of residue classes at the first power of five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {r : Finset ι} {w : ResidueField A} {B : Polynomial A}
    [CharP (ResidueField A) 5]

theorem shape_card {n j l g : ℕ} (h : Shape s m n j l g) : s.card = n+j+l+g := by
  have hc := (counts h.upper).1
  rw [h.extra,h.singles,h.doubles,h.triples] at hc
  omega

theorem shape_total {n j l g : ℕ} (h : Shape s m n j l g) : (∑ i ∈ s, m i) = 3*n+2*j+l := by
  have hc := (counts h.upper).2
  rw [h.singles,h.doubles,h.triples] at hc
  omega

namespace Patch
variable (h : Patch s x m u) (l : Law s x m B)
include h l

theorem three (hb : B.natDegree ≤ 2) (hu : u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape t m 3 0 1 0) :
    (B.map (residue A)).eval z = 0 ∧
    ∀ w : ResidueField A, w ≠ z → (B.map (residue A)).eval w ≠ 0 := by
  have hc := shape_card hs
  obtain ⟨y,a,d,v,g,hv,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,f,hl⟩ := l.down ht g (by rw [hs.triples]; decide)
  have he := p.three_separate hl hs (p.small_unit (by omega)
    (five_scale hu hv (by omega) g.small h.ne)) ((f.degree g.ne).le.trans hb)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have hz := (g.center hi).symm.trans (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  rw [← hz]
  refine ⟨?_,(f.full g.ne g.small l.primitive hl.primitive hb he).2⟩
  by_contra hn
  rw [(f.at_unit g.small hn).2] at he
  contradiction

theorem five_one (hb : B.natDegree ≤ 2) (hu : u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape t m 5 0 0 0)
    (hr : r = fibre s (red x) w) (hp : 0 < num r m 3) (hg : num r m 0 = 0)
    (hn : 0 < num r m 1) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num t m 3 by rw [hs.triples]; decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  obtain ⟨H,c,hH,_,he⟩ := h.quotient l
  have hi' := he i ((ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) hi) hm
  have hj'' := he j ((hr.symm ▸ fibre_sub _ _ _ : r ⊆ s) hj) hj'
  let P := B^7*((part s x m 2)^4*part s x m 1*H)
  let Q := (part s x m 0)^2
  have hh : P.eval (x i) * Q.eval (x j) = P.eval (x j) * Q.eval (x i) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.ne)
    simp only [P,Q,eval_mul,eval_pow] at hi' hj'' ⊢
    rw [← mul_assoc,hi',← mul_assoc (u^2),hj'',mul_right_comm]
  have hv := (h.five_lift l hb ht hs hu).1 i hi
  have ha : IsUnit (P.eval (x i) * Q.eval (x j)) := by
    simp only [P,Q,eval_mul,eval_pow]
    exact ((hv.pow _).mul ((((part_unit ht hi hs.doubles).pow _).mul
      (part_unit ht hi hs.singles)).mul (hH.unit _))).mul ((part_unit hr hj hg).pow _)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hn
  obtain ⟨hk,hk'⟩ := mem_fibre.mp hk
  have h₀ : residue A ((part s x m 1).eval (x j)) = 0 := by
    rw [← eval_map_apply,part_map]
    rw [hr] at hj hk
    change (part s (red x) m 1).eval (red x j) = 0
    rw [(mem_fibre.mp hj).2,← (mem_fibre.mp hk).2]
    exact sites_eval _ (mem_fibre.mpr ⟨(mem_fibre.mp hk).1,hk'⟩)
  rw [hh,← residue_ne_zero_iff_isUnit] at ha
  apply ha
  simp [P,eval_mul,h₀]

end Patch

end J2.Twenty345
