module

public import J2.Direct.Series

/-! # A single finite system for the direct triples of §3.5 -/

@[expose] public section
namespace J2.Direct
open Check

def block (i n : ℕ) : Series := fun j =>
  if j ≤ n then (label (32*i+j),1) else (1,0)

def inputA (k : ℕ) : Series := fun j =>
  if j = 1 then (1,0) else if j = k+1 then (1,1) else block 0 (k+1) j

def inputC (k : ℕ) : Series := fun j =>
  if j = 0 then (label 0,1) else if j = 1 then (1,0) else block 2 (k+1) j

def test (k : ℕ) : Check.System :=
  equations k (inputA k) (block 1 (2*k+1)) (inputC k) (block 3 (2*k+1)) (block 4 (3*k+1))

variable {K : Type*} [Field K] {k : ℕ} {a b c d e : ℕ → K}

def slots (a b c d e : ℕ → K) (i : ℕ) : K :=
  (match i/32 with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e) (i%32)

theorem read_block {v : ℕ → K} {f : ℕ → K} {i n : ℕ}
    (hi : i < 5) (hn : n < 32) (hf : ∀ {j}, n < j → f j = 0)
    (hv : ∀ j, j < 32 → v (32*i+j) = f j) :
    Reads (fun t => v (decode t)) (block i n) f := by
  intro j
  unfold block
  split
  · simp only [Int.cast_one,one_mul]
    exact (value_label v (by omega)).trans (hv _ (by omega))
  · simp [hf (j := j) (by omega)]

def Impossible (K : Type*) [Field K] (k : ℕ) :=
  ∀ {σ : ℕ → K}, Solution σ (test k) → value σ (label 96) ≠ 0 →
    value σ (label 33) - value σ (label 0)*value σ (label 2) ≠ 0 → False

variable [CharZero K]

theorem Rows.apply (h : Rows k a b c d e) (hk : k ≤ 10) (hm : a (k+1) = 1)
    (hi : Impossible K k) : False := by
  let v := slots a b c d e
  let σ := fun t => v (decode t)
  have ha : Reads σ (block 0 (k+1)) a := by
    apply read_block (by decide) (by omega) h.au
    intro j hj
    simp [v,slots,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
  have hb : Reads σ (block 1 (2*k+1)) b := by
    apply read_block (by decide) (by omega) h.bu
    intro j hj
    simp only [v,slots,show (32*1+j)/32 = 1 by omega,show (32*1+j)%32 = j by omega]
  have hc : Reads σ (block 2 (k+1)) c := by
    apply read_block (by decide) (by omega) h.cu
    intro j hj
    simp only [v,slots,show (32*2+j)/32 = 2 by omega,show (32*2+j)%32 = j by omega]
  have hd : Reads σ (block 3 (2*k+1)) d := by
    apply read_block (by decide) (by omega) h.du
    intro j hj
    simp only [v,slots,show (32*3+j)/32 = 3 by omega,show (32*3+j)%32 = j by omega]
  have he : Reads σ (block 4 (3*k+1)) e := by
    apply read_block (by decide) (by omega) h.eu
    intro j hj
    simp only [v,slots,show (32*4+j)/32 = 4 by omega,show (32*4+j)%32 = j by omega]
  have h₀ : value σ (label 0) = a 0 := value_label v (by decide : 0 < 512)
  have hA : Reads σ (inputA k) a := by
    intro j
    unfold inputA
    split
    · subst j; simp [h.a1]
    split
    · subst j; simp [value_one,hm]
    · exact ha j
  have hC : Reads σ (inputC k) c := by
    intro j
    unfold inputC
    split
    · subst j; simp [h₀,h.c0]
    split
    · subst j; simp [h.c1]
    · exact hc j
  apply hi (h.solution hm hA hb hC hd he)
  · exact (value_label v (by decide : 96 < 512)).trans_ne h.low.1
  · unfold σ
    rw [value_label v (by decide : 33 < 512),value_label v (by decide : 0 < 512),
      value_label v (by decide : 2 < 512)]
    exact h.low.2

theorem exclude [IsAlgClosed K] {P Q H : Plane K} {z : K} {r s : ℕ}
    (u : Family k r s) (hk : k ≤ 10) (hi : Impossible K k)
    (h : Branch P Q H z 16 r s 12 4 4 1 4 3 3) : False := by
  obtain ⟨_,_,_,_,_,hh⟩ := rows u h
  obtain ⟨_,_,_,_,_,hh',ha⟩ := hh.monic
  exact hh'.apply hk ha hi

end J2.Direct
