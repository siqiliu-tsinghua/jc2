module

public import J2.ThreeEightyFour.TriadAnchors

/-! # The two-place filtration and the possible leading rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

variable {p q : Place K} {L : ℤ}

def Place.Reach (p : Place K) (P : Plane K) (L : ℤ) :=
  ∃ A B, p.Trace P L A B

structure Frame (b : K) (f : K[X]) (p q : Place K) (P : Plane K) (n : ℕ) : Prop where
  hy : Bound (axis 1) P (↑n)
  inf : Infinity (correction b f) P 16
  atL : p.Reach P 45
  atR : q.Reach P 45

def layer (b u : K) (f g A : K[X]) (i j k : ℕ) :=
  along (base b)^i * (along A * W b f^j * cubic b u f g^k)

omit [IsAlgClosed K]
section
omit [CharZero K]

theorem Place.Trace.reach (h : p.Trace P L A B) (he : 45 ≤ L) : p.Reach P 45 := by
  by_cases h₀ : L = 45
  · exact ⟨_,_,h₀ ▸ h⟩
  by_cases h₁ : L = 46
  · exact ⟨_,_,h.lower_one (by omega)⟩
  exact ⟨_,_,h.lower (by omega)⟩

theorem Place.Reach.sub (h : p.Reach P L) (e : p.Reach Q L) : p.Reach (P-Q) L := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨_,_,hq⟩ := e
  exact ⟨_,_,hp.sub hq⟩

theorem Frame.drop (h : Frame b f p q P (n+1)) (hz : slice P (n+1) = 0) :
    Frame b f p q P n :=
  ⟨by simpa using h.hy.drop_slice hz,h.inf,h.atL,h.atR⟩

theorem Frame.cancel (h : Frame b f p q P (n+1)) (e : Frame b f p q R (n+1))
    (hz : slice P (n+1) = slice R (n+1)) : Frame b f p q (P-R) n :=
  (show Frame b f p q (P-R) (n+1) from
    ⟨h.hy.sub e.hy,h.inf.sub e.inf,h.atL.sub e.atL,h.atR.sub e.atR⟩).drop
      (by rw [slice_sub,hz,sub_self])

theorem Anchor.layer (h : Anchor p b d u g) (f A : K[X])
    (he : 45 ≤ 6*(i:ℤ)-4*j+3*k) :
    p.Reach (Triad.layer b u f g A i j k) 45 := by
  apply Place.Trace.reach (((Place.trace_D h.root).pow i).mul
    (((p.trace_along A).mul ((Place.trace_W h.root f).pow j)).mul
      ((Place.trace_cubic h f).pow k)))
  omega

theorem Chart.layer (h : Chart b u f g p q) (ha : A.natDegree ≤ m)
    (hn : n = j+3*k) (he : 45 ≤ 6*(i:ℤ)-4*j+3*k) (hi : 2*(i:ℤ)+m-j+k ≤ 16) :
    Frame b f p q (Triad.layer b u f g A i j k) n := by
  refine ⟨?_,?_,h.left.layer _ _ he,h.right.layer _ _ he⟩
  · exact (((along_bound _).pow i).mul (((along_bound _).mul ((W_bound b f).pow j)).mul
      ((cubic_bound b u f g).pow k))).mono (by omega)
  have hd := Infinity.basic (correction b f) (along_degree (base_degree b).le (-2))
  have hu := Infinity.basic (correction b f) (along_degree ha (-2))
  exact ((hd.pow i).mul ((hu.mul ((W_infinity b h.small).pow j)).mul
    (h.infinity.pow k))).mono (by omega)

theorem layer_top (b u : K) (f g A : K[X]) (i : ℕ) (hn : n = j+3*k) :
    slice (layer b u f g A i j k) n = base b^(i+2*j+8*k)*A := by
  have hw : Bound (axis 1) (W b f) (↑(1:ℕ)) := W_bound b f
  have hc : Bound (axis 1) (cubic b u f g) (↑(3:ℕ)) := cubic_bound b u f g
  have hl : Bound (axis 1) (along A*W b f^j) (↑(j*1:ℕ)) :=
    ((along_bound _).mul (hw.pow j)).mono (by omega)
  have hr : Bound (axis 1) (cubic b u f g^k) (↑(k*3:ℕ)) :=
    (hc.pow k).mono (by omega)
  rw [layer,← map_pow,slice_along_mul,show n = j*1+k*3 by omega,hl.slice_mul hr,
    slice_along_mul,hw.slice_pow,hc.slice_pow,W_top,cubic_top,pow_add,pow_add,pow_mul,pow_mul]
  ring

end

theorem Frame.divides (h : Frame b f p q P n) (e : Chart b u f g p q)
    (hi : 6*i ≤ 16*n+50-3*(n/3)) : base b^i ∣ slice P n := by
  obtain ⟨_,_,h₁⟩ := h.atL
  obtain ⟨_,_,h₂⟩ := h.atR
  apply both e.bn
  · simpa [e.atL] using h₁.estimate e.left.zn h.hy (i := i) (by omega)
  · rw [← e.atR]
    exact h₂.estimate e.right.zn h.hy (by omega)

theorem Frame.gap (h : Frame b f p q P (n+1)) (e : Chart b u f g p q)
    (hi : 6*((16+5*(n+1))/2+1) ≤ 16*(n+1)+50-3*((n+1)/3)) :
    Frame b f p q P n := by
  apply h.drop
  by_contra hx
  have hh := natDegree_le_of_dvd (h.divides e hi) hx
  rw [natDegree_pow,base_degree] at hh
  have ht := h.inf.degree h.hy (n := 16+5*(n+1)) (by omega)
  omega

variable {p q : Place K} {r : ℕ}

theorem Frame.peel (h : Frame b f p q P (n+1)) (e : Chart b u f g p q)
    (i j k m : ℕ) (hn : n+1 = j+3*k) (he : 45 ≤ 6*(i:ℤ)-4*j+3*k)
    (hi : 2*(i:ℤ)+m-j+k = 16) (hl : 6*(i+2*j+8*k) ≤ 16*(n+1)+50-3*((n+1)/3)) :
    ∃ A, A.natDegree ≤ m ∧ Frame b f p q (P-layer b u f g A i j k) n := by
  obtain ⟨A,ha,hh⟩ := quotient (h.divides e hl)
    (h.inf.degree h.hy (n := 2*(i+2*j+8*k)+m) (by omega))
  exact ⟨A,ha,h.cancel (e.layer ha hn he hi.le) (hh.trans (layer_top _ _ _ _ _ _ hn).symm)⟩

theorem Frame.scalar (h : Frame b f p q P (n+1)) (e : Chart b u f g p q)
    (i j k : ℕ) (hn : n+1 = j+3*k) (he : 45 ≤ 6*(i:ℤ)-4*j+3*k)
    (hi : 2*(i:ℤ)+0-j+k = 16) (hl : 6*(i+2*j+8*k) ≤ 16*(n+1)+50-3*((n+1)/3)) :
    ∃ c : K, Frame b f p q (P-layer b u f g (C c) i j k) n := by
  obtain ⟨A,ha,hh⟩ := h.peel e i j k 0 hn he hi hl
  rw [eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)] at hh
  exact ⟨_,hh⟩

end J2.ThreeEightyFour.Triad
