module

public import J2.Seven360.Fourth.Clock.Seeds

/-! # Packed verification of the six remaining equations -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


structure Witness where
  aux : List (Codes × Codes)
  eqs : List (ℕ × Bool × Codes)
  mult : Multipliers

def both (w : ℕ) (a : Block) :=
  correct w a.1 && correct w a.2

def initial (w : ℕ) (a : Block) :=
  both w (put 1 (lit 17) a.1,put 1 (lit 17) a.2)

def pick {α : Type*} (right : Bool) (x : α × α) : α := if right then x.2 else x.1

def checks (w : ℕ) (a b : ℕ → Block) (p : ℕ × Bool × Codes) :=
  4 ≤ p.1 && p.1 ≤ 6 && correct w
    (merge (pick p.2.1 (feed a b p.1)) (scale 1 (residue 5189 (-1)) (openCodes p.2.2)))

def verify (d : Data) (q : Witness) :=
  let a := seed d
  let b := schemes q.aux
  initial d.w (feed a b 0) &&
    [1,2,3].all (fun n => both d.w (feed a b n)) &&
    q.eqs.all (checks d.w a b) &&
    correct d.w (put 1 (lit 1) (wideSum (q.eqs.map fun p => openCodes p.2.2) q.mult))

variable [CharP K 5189] {σ : ℕ → K} {a b : ℕ → Block} {m f g : Layers K}
  {r : Block} {x : K × K}

theorem both_ok (ht : value σ 2 ^ 26 = w) (h : Reveals σ r x) (hr : both w r = true) :
    x = 0 := by
  rw [both,Bool.and_eq_true] at hr
  exact Prod.ext (correct_ok ht h.1 hr.1) (correct_ok ht h.2 hr.2)

theorem initial_ok (ht : value σ 2 ^ 26 = w) (h : Reveals σ r x) (hr : initial w r = true) :
    x+((17,17) : K × K) = 0 := by
  have h₀ := h.1.put 1 (constant _ 17)
  have h₁ := h.2.put 1 (constant _ 17)
  rw [value_one,one_mul,Nat.cast_ofNat,add_comm] at h₀ h₁
  exact both_ok ht ⟨h₀,h₁⟩ hr

theorem read_ok (ht : value σ 2 ^ 26 = w) (h : Reads σ a m) (k : Reads σ b g)
    (hh : ∀ n, 4 ≤ n → n ≤ 6 → combine m g n = 0) (l : List (ℕ × Bool × Codes))
    (hc : l.all (checks w a b) = true) :
    Relations σ 2 (l.map fun p => openCodes p.2.2) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have hy := List.all_eq_true.mp hc p hp
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hy
  have hx := feed_ok h k p.1
  rw [hh p.1 hy.1.1 hy.1.2] at hx
  have hs : Means σ 2 (pick p.2.1 (feed a b p.1)) 0 := by
    unfold pick
    split
    · exact hx.2
    exact hx.1
  obtain ⟨u,hu⟩ := open_ok σ p.2.2
  have hz := correct_ok ht (hs.merge (hu.scalar (residue_ok (by decide : 0 < 5189) _ (-1)))) hy.2
  simp at hz
  rwa [hz] at hu

def Obstruction (d : Data) : Prop :=
  ∀ {K : Type*} [Field K] [CharP K 5189] (m g : Layers K) (t : K), Models d m t →
    operator 17 (expression m) (expression g) = -17 → False

theorem certified (d : Data) (q : Witness) (hv : verify d q = true) : Obstruction d := by
  intro K _ _ m g t h he
  obtain ⟨σ,f,ht,hf,h₀,hh⟩ := seed_ok h
  rw [hh] at he
  have hp : value σ 2 ^ 26 = d.w := ht ▸ h.power
  obtain ⟨i,hi⟩ := schemes_ok σ q.aux
  simp only [verify,Bool.and_eq_true] at hv
  obtain ⟨hg,hg'⟩ := equations he
  have ha : (f 0).1 ≠ 0 := by rw [h₀,h.first];exact one_ne_zero
  have hb : (f 0).2 ≠ 0 := by rw [h₀]; exact h.unit
  have h₁ : ∀ n, n ≤ 6 → combine f i n = combine f g n := by
    apply triangular ha hb
    intro n hn
    by_cases hn' : n = 0
    · subst n
      exact add_right_cancel ((initial_ok hp (feed_ok hf hi 0) hv.1.1.1).trans hg.symm)
    have hm : n ∈ [1,2,3] := by simp;omega
    exact (both_ok hp (feed_ok hf hi n) (List.all_eq_true.mp hv.1.1.2 n hm)).trans
      (hg' n (by omega) (by omega)).symm
  have h₂ := read_ok hp hf hi (fun n hn h => (h₁ n h).trans (hg' n (by omega) h)) _ hv.1.2
  have h₃ := correct_ok hp ((h₂.wideSum q.mult).put 1 (word_one _)) hv.2
  simp [value_one] at h₃

end Clock

end Fourth

end J2.Seven360
