module

public import J2.Check.Step

/-! # Deriving sparse polynomial consequences, including vanishing of a square -/

@[expose] public section
namespace J2.Check

def consequence (db fresh : Book) (cs : List Cert) :=
  verify (db.map form) fresh cs

def square (db : Book) (f : Fact) (c : Cert) :=
  checks (db.map form) (0,1,mul (form f) (form f)) c.1 c.2

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K} {db fresh : Book}
  {f : Fact} {c : Cert} {cs : List Cert}

omit [CharZero K] in
theorem Holds.zeros (h : Holds σ db) : Zeroes σ (db.map form) := by
  intro p hp
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
  exact h _ hg

theorem Holds.derive (h : Holds σ db) (he : consequence db fresh cs = true) : Holds σ fresh :=
  h.zeros.verify he

theorem Holds.square (h : Holds σ db) (he : Check.square db f c = true) :
    Holds σ (f::db) := by
  have hh := h.zeros.check he
  change eval σ (mul (form f) (form f)) = 0 at hh
  rw [eval_mul,mul_self_eq_zero] at hh
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · exact hh
  exact h g hg

end J2.Check
