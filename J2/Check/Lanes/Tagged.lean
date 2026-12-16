module

public import J2.Check.Lanes.Byte

/-! # Verifying a sum of packed products in separate intervals -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes.Tagged

/-- Tags are arbitrary. Their only purpose is to split a large sum into
independent checks. They need not agree with any grading of the ring. -/
abbrev Blocks := List (ℕ × Expr)
abbrev Groups := List (ℕ × Codes)

def unpack (s : Groups) : Blocks := s.map fun t => (t.1, loadBase 256 t.2)

def combine : Blocks → Expr
  | [] => []
  | (_,f)::l => merge f (combine l)

def band (a b : ℕ) : Blocks → Expr
  | [] => []
  | (i,f)::l =>
    if a ≤ i && i < b then merge f (band a b l) else band a b l

def product (s t : Blocks) : Blocks :=
  s.flatMap fun a => t.map fun b => (a.1+b.1,mul a.2 b.2)

def bounded (n : ℕ) (s : Blocks) : Bool := s.all fun t => decide (t.1 < n)

/-- The rules only use evaluation in the receiving field. No
uniqueness of the values of cells of excessive degree is needed. -/
inductive Total {K : Type*} [Field K] (σ : ℕ → K) (x y : K) : Blocks → K → Prop
  | nil : Total σ x y [] 0
  | cons {n : ℕ} {f : Expr} {l : Blocks} {a b : K} :
      Means σ x y f a → Total σ x y l b → Total σ x y ((n,f)::l) (a+b)

variable {K : Type*} [Field K] {σ : ℕ → K} {x y u v : K} {s t : Blocks} {a b n p : ℕ}

theorem Total.add (h : Total σ x y s u) (g : Total σ x y t v) :
    Total σ x y (s ++ t) (u+v) := by
  induction h with
  | nil => simpa using g
  | cons hf _ ih => rw [add_assoc]; exact .cons hf ih

theorem Total.times {f : Expr} (g : Total σ x y t v) (h : Means σ x y f u) (n : ℕ) :
    Total σ x y (t.map fun b => (n+b.1,mul f b.2)) (u*v) := by
  induction g with
  | nil => rw [mul_zero]; exact .nil
  | cons hg _ ih =>
    rw [mul_add]
    exact .cons (h.prod hg) ih

theorem Total.mul (h : Total σ x y s u) (g : Total σ x y t v) :
    Total σ x y (product s t) (u*v) := by
  induction h with
  | nil => rw [zero_mul]; exact .nil
  | @cons n f l a b hf _ ih =>
    rw [add_mul,product,List.flatMap_cons]
    exact (g.times hf n).add ih

theorem Total.combine (h : Total σ x y s u) : Means σ x y (Tagged.combine s) u := by
  induction h with
  | nil => exact .nil
  | cons hf _ ih => exact hf.add ih

theorem load (σ : ℕ → K) (x y : K) (l : Groups) :
    ∃ v, Total σ x y (unpack l) v := by
  induction l with
  | nil => exact ⟨0,.nil⟩
  | cons t l ih =>
    obtain ⟨v,hv⟩ := load_base_ok σ x y 256 t.2
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,.cons hv hw⟩

/-- Take all tail sums in a single induction, so they remain compatible
even if a cell is too large for its encoding to be unique. -/
theorem Total.tails (h : Total σ x y s u) :
    ∃ z : ℕ → K, z 0 = u ∧ (∀ n, bounded n s → z n = 0) ∧
      ∀ a b, a ≤ b → Means σ x y (band a b s) (z a - z b) := by
  induction h with
  | nil => exact ⟨fun _ => 0,rfl,fun _ _ => rfl,fun _ _ _ => by rw [sub_zero]; exact .nil⟩
  | @cons i f s u v hf _ ih =>
    obtain ⟨z,h₀,hend,hz⟩ := ih
    refine ⟨fun j => (if j ≤ i then u else 0) + z j,by simp [h₀],?_,?_⟩
    · intro n hn
      rw [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hn
      change i < n ∧ bounded n s at hn
      dsimp only
      rw [ite_eq_right (not_le.mpr hn.1),hend n hn.2,add_zero]
    intro a b hab
    have ht := hz a b hab
    simp only [band,Bool.and_eq_true,decide_eq_true_eq]
    split
    · rename_i hi
      rw [ite_eq_left hi.1,ite_eq_right (not_le.mpr hi.2),zero_add,add_sub_assoc]
      exact hf.add ht
    rename_i hi
    by_cases ha : a ≤ i
    · rw [ite_eq_left ha,ite_eq_left (by omega : b ≤ i),add_sub_add_left_eq_sub]
      exact ht
    rw [ite_eq_right ha,ite_eq_right (by omega : ¬b ≤ i),zero_add,zero_add]
    exact ht

inductive Covered (p : ℕ) (s : Blocks) : ℕ → Prop
  | start : Covered p s 0
  | next {a b : ℕ} : Covered p s a → a ≤ b → vanish p (band a b s) = true → Covered p s b

theorem Total.zero [CharP K p] (h : Total σ x y s u) (hp : p ≤ 256)
    (hc : Covered p s n) (he : bounded n s = true) : u = 0 := by
  obtain ⟨z,h₀,hend,hz⟩ := h.tails
  suffices z n = u by rw [← this,hend n he]
  clear he
  induction hc with
  | start => exact h₀
  | next _ hab hv ih =>
    exact (sub_eq_zero.mp ((hz _ _ hab).zero_byte hp hv)).symm.trans ih

/-- Compare a grouped input with the original polynomial. The negative
copy is evaluated in the prime field before it is packed. -/
def reads (p x y : ℕ) (f : Check.Sum) (g : Groups) :=
  vanish p (merge (combine (unpack g)) (gather p x y (times (1,-1) f)))

theorem equation [CharP K p] {f : Check.Sum} {g : Groups} {i j : ℕ}
    (h : Check.eval σ f = 0) (hp : 0 < p) (hq : p ≤ 256) (he : reads p i j f g = true)
    (m : Groups) :
    Total σ (value σ i) (value σ j) (product (unpack g) (unpack m)) 0 := by
  obtain ⟨v,hv⟩ := load σ (value σ i) (value σ j) g
  obtain ⟨w,hw⟩ := load σ (value σ i) (value σ j) m
  have hh := (hv.combine.add (gather_ok σ hp i j (times (1,-1) f))).zero_byte hq he
  simp only [eval_times,h,mul_zero,add_zero] at hh
  simpa only [hh,zero_mul] using hv.mul hw

theorem Total.join (h : Total σ x y s 0) (g : Total σ x y t 0) :
    Total σ x y (s ++ t) 0 := by
  simpa only [zero_add] using h.add g

def unit (s : Blocks) : Blocks := (0,[(1,.lit 1)])::s

theorem Total.contradiction [CharP K p] (h : Total σ x y s 0) (hp : p ≤ 256)
    (hc : Covered p (unit s) n) (he : bounded n (unit s) = true) : False := by
  have hu : Means σ x y [(1,.lit 1)] 1 :=
    Means.atom (by simpa using Cell.lit_ok x y 1)
  exact one_ne_zero ((add_zero (1:K)).symm.trans ((Total.cons hu h).zero hp hc he))

end J2.Check.Lanes.Tagged
