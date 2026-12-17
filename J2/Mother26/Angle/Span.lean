module

public import J2.Mother26.Angle.Encoding

/-! # A certificate for cancellation of a power of the last coefficient

The input carries one (weight, word) pair for each known relation.
A step specifies a homogeneous polynomial and an expression for its
product by a power of the sixth variable in the previous relations. -/

@[expose] public section
namespace J2.Mother26.Angle

abbrev Terms := List ℕ
abbrev Table := List (ℕ × Word)
abbrev Combination := List (ℕ × Terms)

-- Each term stores a six-bit coefficient and five four-bit exponents.
-- The first exponent is determined by homogeneity.
def decode (d j : ℕ) : Powers :=
  let b := j%16
  let c := j/16%16
  let f := j/65536%16
  let e := j/4096%16
  let k := j/256%16
  ⟨d-(2*b+3*c+4*k+5*e+6*f),b,c,k,e,f⟩

def pack (d : ℕ) : Terms → Word
  | [] => (0,0)
  | i::r =>
    let m := decode d (i/64)
    if m.wt == d then plus (atom m.key (i%64)) (pack d r) else pack d r

def lookup (t : Table) (i : ℕ) : ℕ × Word := t[i]?.getD (0,0,0)

def combine (t : Table) (d : ℕ) : Combination → Word
  | [] => (0,0)
  | (i,s)::r =>
    let p := lookup t i
    if p.1 ≤ d then plus (times p.2 (pack (d-p.1) s)) (combine t d r) else combine t d r

structure Step where
  wt : ℕ
  factor : ℕ
  out : Terms
  proof : Combination

def Step.row (s : Step) : ℕ × Word := (s.wt,pack s.wt s.out)
def Step.check (s : Step) (t : Table) : Bool :=
  let d := s.wt + 6*s.factor
  decide (d ≤ 28) && valid 6200
    (plus (times s.row.2 (atom s.factor 1)) (combine t d s.proof))

def run (t : Table) : List Step → Bool
  | [] => true
  | s::ss => s.check t && run (s.row::t) ss

def extend (t : Table) : List Step → Table
  | [] => t
  | s::ss => extend (s.row::t) ss

variable {K : Type*} [Field K] {σ : ℕ → K} {t : Table} {d : ℕ} {u v : Word} {a b : K}

theorem Encodes.lift (h : Encodes σ d u a) (k : ℕ) :
    Encodes σ (d+k) u (a*σ 1^k) := by
  have hg := single (σ := σ) ⟨k,0,0,0,0,0⟩ 1 (d := k) (by simp [Powers.wt])
  simpa [Powers.key,Powers.val,times,atom] using h.mul hg

theorem Encodes.scale_nat (h : Encodes σ d u a) (n : ℕ) :
    Encodes σ d (times (n,n) u) (n*a) := by
  have hg := single (σ := σ) ⟨0,0,0,0,0,0⟩ n (d := 0) rfl
  simpa [Powers.key,Powers.val,atom] using hg.mul h

theorem pack_sound (σ : ℕ → K) (d : ℕ) (s : Terms) : ∃ a, Encodes σ d (pack d s) a := by
  induction s with
  | nil => exact ⟨0,.nil⟩
  | cons i s ih =>
    obtain ⟨a,ha⟩ := ih
    rw [pack]
    split
    · exact ⟨_,Encodes.push _ _ (beq_iff_eq.mp ‹_›) ha⟩
    exact ⟨_,ha⟩

def Holds (σ : ℕ → K) (t : Table) := ∀ p ∈ t, Encodes σ p.1 p.2 0

theorem Holds.cons (h : Holds σ t) (he : Encodes σ d u 0) : Holds σ ((d,u)::t) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact he
  exact h p hp

theorem Holds.lookup (h : Holds σ t) (i : ℕ) :
    Encodes σ (Angle.lookup t i).1 (Angle.lookup t i).2 0 := by
  unfold Angle.lookup
  cases hh : t[i]? with
  | some p => exact h p (List.mem_of_getElem? hh)
  | none => exact .nil

theorem Holds.combine (h : Holds σ t) (d : ℕ) (s : Combination) :
    Encodes σ d (Angle.combine t d s) 0 := by
  induction s with
  | nil => exact .nil
  | cons i s ih =>
    obtain ⟨i,p⟩ := i
    rw [Angle.combine]
    split
    · rename_i hd
      obtain ⟨a,ha⟩ := pack_sound σ (d-(Angle.lookup t i).1) p
      have hb := (h.lookup i).mul ha
      rw [Nat.add_sub_of_le hd,zero_mul] at hb
      simpa only [zero_add] using hb.add ih
    exact ih

variable [CharP K 37]

theorem Holds.zero (h : Holds σ t) (hu : Encodes σ d u a) (s : Combination)
    (hd : d ≤ 28) (hv : valid 6200 (plus u (Angle.combine t d s)) = true) : a = 0 := by
  simpa using (hu.add (h.combine d s)).zero hd hv

theorem Holds.step (h : Holds σ t) (h₆ : σ 6 ≠ 0) (s : Step) (hs : s.check t = true) :
    Holds σ (s.row::t) := by
  simp only [Step.check,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨a,ha⟩ := pack_sound σ s.wt s.out
  have hv := Encodes.single (σ := σ) ⟨0,0,0,0,0,s.factor⟩ 1
    (d := 6*s.factor) (by simp [Powers.wt])
  simp only [Powers.key,mul_zero,zero_add] at hv
  have hz := h.zero (ha.mul hv) s.proof hs.1 hs.2
  simp only [Powers.val,Nat.cast_one,pow_zero,one_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ h₆)] at ha
  exact h.cons ha

theorem Holds.run (h : Holds σ t) (h₆ : σ 6 ≠ 0) {ss : List Step}
    (hs : Angle.run t ss = true) : Holds σ (extend t ss) := by
  induction ss generalizing t with
  | nil => exact h
  | cons s ss ih =>
    rw [Angle.run,Bool.and_eq_true] at hs
    exact ih (h.step h₆ s hs.1) hs.2

theorem Holds.first (h : Holds σ t) (h₆ : σ 6 ≠ 0) (s : Combination)
    (hv : valid 6200 (plus (atom 4 1) (Angle.combine ((1,atom 0 1)::t) 24 s)) = true) :
    σ 1 ≠ 0 := by
  intro hz
  have ha := Encodes.single (σ := σ) ⟨1,0,0,0,0,0⟩ 1 (d := 1) rfl
  have hb := Encodes.single (σ := σ) ⟨0,0,0,0,0,4⟩ 1 (d := 24) rfl
  simp only [Powers.val,pow_zero,mul_one,one_mul,Nat.cast_one,pow_one,hz] at ha hb
  exact pow_ne_zero 4 h₆ ((h.cons ha).zero hb s (by decide) hv)

end J2.Mother26.Angle
