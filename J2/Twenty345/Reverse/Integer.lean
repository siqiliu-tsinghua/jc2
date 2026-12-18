module

public import J2.Twenty345.Reverse.Observe

/-! # An integral split into two groups of twenty is incompatible with three rows per group -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}

theorem arithmetic {p q i j : ℕ} (hp : p+q = 6) (hi : i+j = 1917)
    (ha : Order 20 30 345 p i) (hb : Order 20 30 345 q j) : False := by
  have hl : p ≤ 6 := by omega
  unfold Order at ha hb
  obtain rfl : q = 6-p := by omega
  interval_cases p <;>
    norm_num at ha hb <;> omega

theorem half_impossible (h : Input P Q R f J) (hp : Level (dir 1 1) P 40)
    (hz : (faceCol (dir 1 1) 40 P).rootMultiplicity z = 20) : False := by
  obtain ⟨hs,i,M,t,hi,hn⟩ := observe h (r := 1) (l := 1) hp (a := 5) rfl
    (by decide) (by decide) 3000
  obtain rfl : i = 1917 := by omega
  have hw (j : Fin 6) : j.val ≤ 5 := by omega
  have he : (border (reindex (dir 1 1) (40*(↑(1:ℕ):ℤ)) 1 P)).rootMultiplicity z = 20 := by
    change Bound (dir 1 1) P (40*(↑(1:ℕ):ℤ)) at hp
    rw [hp.border_reindex]
    exact hz
  obtain ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp',hj,td,tg,_,_,ha,hb⟩ :=
    t.select (k := 20) (l := 20) (by decide) (by decide) he (by decide) hw hw hn
  have hr : Moment.Ratio _ _ 30 345 (-3) := MomentOrder.ratio_of_source hs
  exact arithmetic hp' hj
    (td.order (by decide) hr (by decide) (by omega)
      (fun a => hw (r a)) (fun a => hw (s a)) ha)
    (tg.order (by decide) hr (by decide) (by omega)
      (fun a => hw (w a)) (fun a => hw (x a)) hb)

theorem diagonal (h : Input P Q R f J) (hp : Level (dir 1 1) P 40) :
    ∃ z : K, PureRow (dir 1 1) P 40 z := by
  let g := faceCol (dir 1 1) 40 P
  have ht : Top (dir 1 1) P 40 := top_of_mem (by simpa [Level] using hp)
    (vertex h) (by simp [wt_idx])
  have hd : g.natDegree = 40 := by
    simpa [g] using hp.faceCol_degree (vertex h) (by decide) (by decide)
  have hf : g ≠ 0 := ht.faceCol_ne (by decide)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g (by
    rw [degree_eq_natDegree hf,hd];exact_mod_cast (by decide : (40:ℕ) ≠ 0))
  have h₀ := (rootMultiplicity_pos hf).mpr hz
  have he := (order_le_degree g z).trans_eq hd
  have hb : 20 ∣ g.rootMultiplicity z := by
    simpa [g] using blocks h (r := 1) (l := 1) hp (by decide) (by decide) (by decide) z
  have hn : g.rootMultiplicity z ≠ 20 := fun he => half_impossible h hp he
  have hh : g.rootMultiplicity z = 40 := by omega
  refine ⟨z,?_⟩
  simpa [PureRow,g] using (full_multiplicity hf hd hh)

end J2.Twenty345.Reverse
