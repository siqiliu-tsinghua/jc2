module

public import J2.Check.ProjectRows
public import J2.Good.Horner

/-! # Weighted reduction of bilinear systems with rationally parametrized coefficients -/

@[expose] public section
noncomputable section
namespace J2.Check

open Good IsLocalRing

/-- Each triple gives a coefficient, its residue, and the numerator in the common
    parameter. The denominator is read from the identities already checked. -/
abbrev Specials := List (ℕ × ℕ × List ℤ)

def fixedBook (s : Specials) : Book := s.map fun (x,r,_) => (x,1,[(1,r)])

def specializes (p y r : ℕ) (db : Book) (s : Specials) :=
  s.all fun (x,b,l) =>
    let t := lookup x db
    (t.2 == Horner.encode y l) && decide (¬p ∣ t.1) &&
      decide (Horner.val (r : ZMod p) l = t.1*b)

variable {K : Type*} [Field K] {σ : ℕ → K} {O : ValuationSubring K}
  {S : System} {rs : List (ℕ × ℕ)} {l : List ℕ} {w : ℕ → ℕ} {k p y r : ℕ}
  {db : Book} {s : Specials}

theorem Holds.specializes [CharP (ResidueField O) p] (h : Holds σ db) (hp : Nat.Prime p)
    (hr : Red O (value σ y) r) (hs : specializes p y r db s) :
    ∀ t ∈ s, Red O (value σ t.1) t.2.1 := by
  let : _root_.Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_refl p) (ResidueField O)
  rintro ⟨x,b,l⟩ ht
  have he := List.all_eq_true.mp hs _ ht
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  have hv := h.lookup x
  rw [he.1.1,Horner.encode_eval] at hv
  have hm := congrArg φ he.2
  rw [map_mul,Horner.map_val,map_natCast,map_natCast,map_natCast] at hm
  have hn : ((Check.lookup x db).1:ResidueField O) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p]; exact he.1.2
  exact (Horner.red hr l).solve (Red.nat _ _) hn hv.symm hm.symm

theorem Solution.projectBook [IsAlgClosed K] [CharP (ResidueField O) p]
    (h : Solution σ S) (hd : Holds σ db) (hp : Nat.Prime p)
    (hr : Red O (value σ y) r) (hs : specializes p y r db s)
    (hx : ∀ x ∈ s.map Prod.fst ++ l, Nat.Prime x)
    (ht : ∀ x ∈ s.map Prod.fst, w x = 0)
    (hl : ∀ x ∈ l, 0 < w x)
    (hg : ∀ f ∈ Check.plain S rs, sameWeight (s.map Prod.fst ++ l) w k f = true)
    (hn : ∃ i ∈ l, value σ i ≠ 0) :
    ∃ ρ : ℕ → ResidueField O, Solution ρ (restrictRows S rs) ∧
      Holds ρ (fixedBook s) ∧ ∃ i ∈ l, value ρ i ≠ 0 := by
  have hi := hd.specializes hp hr hs
  have hu (x : ℕ) (h : x ∈ s.map Prod.fst) : w x = 0 ∧ value σ x ∈ O := by
    refine ⟨ht _ h,?_⟩
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp h
    exact (hi t hm).mem
  obtain ⟨ρ,hρ,hb,hn⟩ := h.projectRows hx hu hl hg hn
  refine ⟨ρ,hρ,?_,hn⟩
  intro f hf
  obtain ⟨⟨x,b,l⟩,hm,rfl⟩ := List.mem_map.mp hf
  have he : value ρ x = b := (hb x (List.mem_map_of_mem hm)).unique (hi _ hm)
  simp [eval_form,eval,value_one,he]

end J2.Check
