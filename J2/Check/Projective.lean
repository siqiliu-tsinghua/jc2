module

public import J2.Good.Valuation
public import J2.Check.Modular

/-! # Projective reduction of sparse weighted equations -/

@[expose] public section
noncomputable section
namespace J2.Check
open IsLocalRing

/-- Compute the weight by removing factors from the supplied finite support.
Running out of fuel, or finding an unknown prime, rejects the monomial. -/
def weightOf (l : List ℕ) (w : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0,m => if m = 1 then some 0 else none
  | k+1,m => if m = 1 then some 0 else
    match l.find? (fun x => m % x == 0) with
    | none => none
    | some x => (weightOf l w k (m/x)).map (w x + ·)

def sameWeight (l : List ℕ) (w : ℕ → ℕ) (k : ℕ) : Sum → Bool
  | [] => true
  | (m,_)::t =>
    match weightOf l w k m with
    | none => false
    | some i => t.all fun s => weightOf l w k s.1 == some i

def graded (l : List ℕ) (w : ℕ → ℕ) (k : ℕ) (ps : List Sum) :=
  (l.all fun x => decide (x.Prime ∧ 0 < w x)) && ps.all (sameWeight l w k)

variable {R K : Type*} [CommRing R] [Field K] {σ : ℕ → K} {τ : ℕ → R} {d : K}
  {m i k p : ℕ} {l : List ℕ} {w : ℕ → ℕ} {s : Sum} {ps : List Sum}

theorem map_value (φ : R →+* K) (τ : ℕ → R) (m : ℕ) :
    φ (value τ m) = value (φ ∘ τ) m := by
  simp only [value,apply_ite φ,map_zero,map_list_prod,List.map_map]

theorem map_eval (φ : R →+* K) (τ : ℕ → R) (s : Sum) :
    φ (eval τ s) = eval (φ ∘ τ) s := by
  induction s with
  | nil => exact map_zero φ
  | cons t ts ih => rw [eval,map_add,map_mul,map_intCast,map_value,ih,eval]

theorem weightOf_value {τ : ℕ → K} (h : ∀ x ∈ l, value τ x = value σ x*d^w x)
    (he : weightOf l w k m = some i) : value τ m = value σ m*d^i := by
  induction k generalizing i m with
  | zero =>
    by_cases hm : m = 1
    · simp [hm,weightOf] at he
      simp [hm,← he,value_one]
    simp [weightOf,hm] at he
  | succ k ih =>
    rw [weightOf] at he
    split at he
    · rename_i hm
      simp only [Option.some.injEq] at he
      simp [hm,← he,value_one]
    split at he
    · contradiction
    rename_i x hx
    have hl := List.mem_of_find?_eq_some hx
    have hm := List.find?_some hx
    have hv : x ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp he
    have hu := ih hj
    conv_lhs => rw [← Nat.mul_div_cancel' hv,value_mul,h _ hl,hu]
    conv_rhs => rw [← Nat.mul_div_cancel' hv,value_mul,pow_add]
    ring

theorem sameWeight_eval {ρ : ℕ → K} (h : ∀ x ∈ l, value ρ x = value σ x*d^w x)
    (he : sameWeight l w k s) (hz : eval σ s = 0) : eval ρ s = 0 := by
  have hu : ∃ i, ∀ t ∈ s, weightOf l w k t.1 = some i := by
    cases s with
    | nil => exact ⟨0,by simp⟩
    | cons t ts =>
      rw [sameWeight] at he
      split at he
      · contradiction
      rename_i j hj
      exact ⟨j,fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ hj)
        (fun hm => beq_iff_eq.mp (List.all_eq_true.mp he v hm))⟩
  obtain ⟨j,hj⟩ := hu
  suffices eval ρ s = eval σ s*d^j by rw [this,hz,zero_mul]
  clear he hz
  induction s with
  | nil => simp [eval]
  | cons t ts ih =>
    rw [eval,eval,ih (fun u hu => hj _ (List.mem_cons_of_mem _ hu)),
      weightOf_value h (hj t List.mem_cons_self)]
    ring

/-- A nonzero characteristic-zero solution would yield a nonzero solution over
a residue field of characteristic p. No coefficient field is chosen in advance. -/
theorem Zeroes.project [CharZero K] [IsAlgClosed K] (h : Zeroes σ ps)
    (hp : p.Prime) (hg : graded l w k ps) (hn : ∃ x ∈ l, value σ x ≠ 0) :
    ∃ (A : ValuationSubring K) (_ : CharP (ResidueField A) p) (ρ : ℕ → ResidueField A),
      Zeroes ρ ps ∧ ∃ i ∈ l, value ρ i ≠ 0 := by
  classical
  obtain ⟨A,ha⟩ := Good.over_prime K hp
  simp only [graded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  let I := {i // i ∈ l}
  let _ : Fintype I := Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)
  obtain ⟨d,_,hd,i,hi⟩ := Good.weighted A (fun i : I => value σ i.val)
    (fun i => w i.val) (fun i => (hg.1 _ i.property).2)
    (by obtain ⟨x,hx,hv⟩ := hn; exact ⟨⟨x,hx⟩,hv⟩)
  let b : I → A := fun j => ⟨value σ j.val*d^w j.val,hd j⟩
  let τ : ℕ → A := fun x => if hx : x ∈ l then b ⟨x,hx⟩ else 0
  have hu (x : ℕ) (hx : x ∈ l) : value τ x = b ⟨x,hx⟩ := by
    rw [value_prime _ (hg.1 x hx).1]
    exact dite_eq_left hx
  have hm : ∀ x ∈ l, value (A.subtype ∘ τ) x = value σ x*d^w x := by
    intro x hx
    rw [← map_value,hu _ hx]
    rfl
  refine ⟨A,ha,residue A ∘ τ,?_,i.val,i.property,?_⟩
  · intro s hs
    have he := sameWeight_eval hm (hg.2 s hs) (h s hs)
    have hz : eval τ s = 0 := A.subtype_injective (by rw [map_eval,map_zero,he])
    rw [← map_eval,hz,map_zero]
  · rw [← map_value,hu _ i.property,show b i = 1 from Subtype.ext hi,map_one]
    exact one_ne_zero

/-- Split a large power membership into smaller combinations of lower weight. -/
def modChunk (p : ℕ) (ps : List Sum) (g : Groups) (s : Sum) :=
  modZero p (add (times (1,-1) s) (grouped ps g))

theorem Zeroes.chunk [CharP K p] {g : Groups} (h : Zeroes σ ps)
    (he : modChunk p ps g s = true) : eval σ s = 0 := by
  have hz := eval_modZero (σ := σ) he
  rw [eval_add,eval_times,h.grouped,value_one] at hz
  simpa using hz

end J2.Check
