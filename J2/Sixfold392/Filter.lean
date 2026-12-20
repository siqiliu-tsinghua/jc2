module

public import J2.Sixfold392.Count

/-! # Dropping pairs outside the requested cell or with known zero coefficient -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def rangeHit (s : Cell) (m : Mark) : Prop :=
  m.pos.i ≤ s.i ∧ s.i ≤ m.pos.i+6 ∧ m.pos.j-1 ≤ s.j ∧ s.j ≤ m.pos.j-1+1

instance (s : Cell) (m : Mark) : Decidable (rangeHit s m) := by
  unfold rangeHit; infer_instance

theorem no_pick {s : Cell} {L : Paint K} (h : ∀ p ∈ L, p.1.i ≤ 6 ∧ p.1.j ≤ 1)
    (hs : ¬(i ≤ s.i ∧ s.i ≤ i+6 ∧ j ≤ s.j ∧ s.j ≤ j+1)) :
    pick s i j L = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨r,z⟩ := p
    rw [pick]
    have hh := h _ (List.mem_cons_self ..)
    split
    · next he => subst s; simp only [Cell.offset] at hs; simp only at hh; omega
    · exact ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))

theorem Mark.miss {s : Cell} {m : Mark} (h : ¬rangeHit s m) :
    m.read a b c d t s = 0 := by
  rw [Mark.read,no_pick _ h,add_zero]
  · split
    · next hs => subst s; unfold rangeHit at h; simp only at h; omega
    · rfl
  · unfold ink
    split
    · simp
    · split <;> simp

abbrev Mask := List (Bool × Cell)

def liveNode (l : Mask) (r : Node) (p : Bool) : Prop :=
  r.src.i = 0 ∨ (p,r.src) ∉ l

instance (l : Mask) (r : Node) (p : Bool) : Decidable (liveNode l r p) := by
  unfold liveNode; infer_instance

def pass (s : Cell) (l : Mask) (q : Shot) : Bool :=
  decide (rangeHit s (shot q.sq q.r q.u) ∧ liveNode l q.r true ∧ liveNode l q.u q.sq)

def survivors (s : Cell) (l : Mask) := allShots.filter (pass s l)

def Killed (l : Mask) (f₁ g₁ : Cell → K) :=
  ∀ p ∈ l, (if p.1 then f₁ else g₁) p.2 = 0

variable {f₁ g₁ : Cell → K} {l₀ : Mask}

theorem Killed.dead (h : Killed l₀ f₁ g₁) {r : Node} {p : Bool} (hr : ¬liveNode l₀ r p) :
    r.co (if p then f₁ else g₁) d = 0 := by
  unfold liveNode at hr
  push Not at hr
  simp [Node.co,hr.1,show (if p then f₁ else g₁) r.src = 0 from h _ hr.2]

theorem Killed.filter (h : Killed l₀ f₁ g₁) (s : Cell) (L : List Shot) :
    count a b c d t f₁ g₁ s (L.filter (pass s l₀)) = count a b c d t f₁ g₁ s L := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    by_cases hp : pass s l₀ q = true
    · simpa only [count,List.filter_cons,hp,ite_true,List.map_cons,List.sum_cons] using
        congrArg (Shot.pay a b c d t f₁ g₁ s q + ·) ih
    have he : Shot.pay a b c d t f₁ g₁ s q = 0 := by
      rw [pass,decide_eq_true_eq] at hp
      unfold Shot.pay
      by_cases h₁ : rangeHit s (shot q.sq q.r q.u)
      · by_cases h₂ : liveNode l₀ q.r true
        · rw [h.dead (show ¬liveNode l₀ q.u q.sq from fun h₃ => hp ⟨h₁,h₂,h₃⟩)]
          ring
        · have hr : q.r.co f₁ d = 0 := h.dead h₂
          rw [hr]; ring
      · rw [Mark.miss h₁,mul_zero]
    simpa only [count,List.filter_cons,hp,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,he,zero_add] using ih


end J2.Sixfold392
