module

public import J2.Mother26.Angle.Span

/-! # A univariate parameter for the reduced angle

Write t = l₂/l₁². The chain starts at l₁²⁰. Each step certifies
l₂ Rᵢ = l₁² Rᵢ₊₁ by a combination of weight 22. Thus linear
combinations of the Rᵢ can be read as polynomials in t. -/

@[expose] public section
namespace J2.Mother26.Angle

abbrev Chain := List (Terms × Combination)

def nextCheck (t : Table) (u v : Word) (s : Combination) : Bool :=
  valid 6200 (plus (plus (times (atom 207 1) u) (times (36,36) v)) (combine t 22 s))

def follow (t : Table) (w : Word) : Chain → Bool
  | [] => true
  | (c,r)::s => nextCheck t w (pack 20 c) r && follow t (pack 20 c) s

def trail (w : Word) : Chain → List Word
  | [] => [w]
  | (c,_)::s => w::trail (pack 20 c) s

def dot : List Word → List ℕ → Word
  | w::s, i::l => plus (times (i,i) w) (dot s l)
  | _,_ => (0,0)

def substitute (s : Chain) (l : List ℕ) := dot (trail (atom 0 1) s) l

variable {K : Type*} [Field K] {σ : ℕ → K} {t : Table} {d : ℕ} {u v : Word} {a b : K}

def poly (x : K) : List ℕ → K
  | [] => 0
  | i::l => i+x*poly x l

def parameter (σ : ℕ → K) := σ 2 / σ 1 ^ 2

variable [CharP K 37]

theorem thirty_seven (K : Type*) [Field K] [CharP K 37] : (37 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 37

theorem neg_one (K : Type*) [Field K] [CharP K 37] : (↑(36:ℕ) : K) = -1 := by
  norm_num
  linear_combination thirty_seven K

theorem Holds.next (h : Holds σ t) (h₁ : σ 1 ≠ 0) (hu : Encodes σ 20 u a)
    (hv : Encodes σ 20 v b) {s : Combination} (hc : nextCheck t u v s = true) :
    b = a*parameter σ := by
  have he := Encodes.single (σ := σ) ⟨0,1,0,0,0,0⟩ 1 (d := 2) rfl
  have hz := h.zero ((he.mul hu).add ((hv.lift 2).scale_nat 36)) s (by decide) hc
  simp only [Powers.val,pow_zero,Nat.cast_one,one_mul,pow_one,mul_one,neg_one K] at hz
  unfold parameter
  rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ h₁)]
  linear_combination -hz

theorem Holds.dot (h : Holds σ t) (h₁ : σ 1 ≠ 0) (hu : Encodes σ 20 u a)
    {s : Chain} (hc : follow t u s = true) (l : List ℕ) (hl : l.length ≤ s.length+1) :
    Encodes σ 20 (Angle.dot (trail u s) l) (a*poly (parameter σ) l) := by
  induction s generalizing u a l with
  | nil =>
    cases l with
    | nil => simpa [poly,Angle.dot] using (Encodes.nil (σ := σ) (d := 20))
    | cons i l =>
      have ht : l = [] := by simpa using hl
      subst l
      simpa [Angle.dot,poly,trail,plus,mul_comm] using hu.scale_nat i
  | cons c s ih =>
    obtain ⟨v,r⟩ := c
    cases l with
    | nil => simpa [poly,Angle.dot] using (Encodes.nil (σ := σ) (d := 20))
    | cons i l =>
      rw [follow,Bool.and_eq_true] at hc
      obtain ⟨b,hb⟩ := pack_sound σ 20 v
      have he := h.next h₁ hu hb hc.1
      rw [he] at hb
      have hs := ih hb hc.2 l (by simpa using hl)
      rw [trail,Angle.dot,poly,mul_add,mul_comm a (i:K),← mul_assoc]
      exact (hu.scale_nat i).add hs

def represents (t : Table) (s : Chain) (u : Word) (l : List ℕ) (r : Combination) : Bool :=
  decide (l.length ≤ s.length+1) &&
    valid 6200 (plus (plus u (times (36,36) (substitute s l))) (combine t 20 r))

variable {s : Chain} {l : List ℕ}

theorem Holds.substitute (h : Holds σ t) (h₁ : σ 1 ≠ 0)
    (hc : follow t (atom 0 1) s = true) (hl : l.length ≤ s.length+1) :
    Encodes σ 20 (Angle.substitute s l) (σ 1^20*poly (parameter σ) l) := by
  have hu := Encodes.single (σ := σ) ⟨20,0,0,0,0,0⟩ 1 (d := 20) rfl
  simp only [Powers.val,Nat.cast_one,pow_zero,one_mul,mul_one] at hu
  exact h.dot h₁ hu hc l hl

theorem Holds.modulus (h : Holds σ t) (h₁ : σ 1 ≠ 0)
    (hc : follow t (atom 0 1) s = true) (hl : l.length ≤ s.length+1)
    (hv : valid 6200 (Angle.substitute s l) = true) :
    poly (parameter σ) l = 0 :=
  (mul_eq_zero.mp ((h.substitute h₁ hc hl).zero (by decide) hv)).resolve_left (pow_ne_zero _ h₁)

theorem Holds.value (h : Holds σ t) (h₁ : σ 1 ≠ 0)
    (hc : follow t (atom 0 1) s = true) (hd : d ≤ 20) (hu : Encodes σ d u a)
    {r : Combination} (hv : represents t s u l r = true) :
    a = σ 1^d * poly (parameter σ) l := by
  simp only [represents,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hg := hu.lift (20-d)
  rw [Nat.add_sub_of_le hd] at hg
  have hz := h.zero (hg.add ((h.substitute h₁ hc hv.1).scale_nat 36)) r (by decide) hv.2
  rw [neg_one K,show σ 1^20 = σ 1^d * σ 1^(20-d) by rw [← pow_add,Nat.add_sub_of_le hd]] at hz
  apply mul_right_cancel₀ (pow_ne_zero (20-d) h₁)
  linear_combination hz

end J2.Mother26.Angle
