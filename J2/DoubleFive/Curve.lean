module

public import J2.DoubleFive.Normalize

/-! # Clearing denominators modulo the leading sextic -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K} {db : Book}
  {p q : Check.Sum}

theorem onCurve (he : eval σ sextic = 0) (hd : Holds σ db) (hp : eval σ p = 0)
    (d : ℕ) (f : Fact) (c : Cert)
    (hc : congruent sextic [substitute db 12 d p] f c = true) :
    eval σ (form f) = 0 := by
  have hs : eval σ (substitute db 12 d p) = 0 := by rw [hd.substitute,hp,mul_zero]
  exact ((empty σ).cons hs).congruent he hc

theorem fromPair (he : eval σ sextic = 0) (hp : eval σ p = 0) (hq : eval σ q = 0)
    (f : Fact) (c : Cert) (hc : congruent sextic [p,q] f c = true) :
    eval σ (form f) = 0 :=
  (((empty σ).cons hq).cons hp).congruent he hc

def projected (db : Book) (xs : List Check.Sum) (ds : List ℕ) :=
  (xs.zip ds).map (fun z => substitute db 12 z.2 z.1)

theorem solveBlock {xs : List Check.Sum} (he : eval σ sextic = 0) (hd : Holds σ db)
    (hs : Zeroes σ xs) (ds : List ℕ) (fresh : Book) (cs : List Cert)
    (hc : batch sextic (projected db xs ds) fresh cs = true) : Holds σ (fresh ++ db) := by
  have hh : Zeroes σ (projected db xs ds) := by
    intro p hp
    obtain ⟨⟨q,n⟩,h,rfl⟩ := List.mem_map.mp hp
    rw [hd.substitute,hs _ (List.of_mem_zip h).1,mul_zero]
  exact (hh.batch he hc).append hd

end Code

end J2.DoubleFive
