module

public import J2.DoubleOctuple.Slide

/-! # Reading the terminal bound and the weighted vanishing along a moving centre -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Site (P Q : Plane K) (a : K) (A : K[X]) : Prop where
  root : A.eval 0 = a
  first : x K^262 ∣ zoom 13 3 (slide A P)
  second : x K^393 ∣ zoom 13 3 (slide A Q)
  test : ∀ {G i v}, i ≤ 52 →
    Value (center a P) (center a (moveY A*G*Q)) 22 512 i v → v = 0
  early : ∀ {G i v}, i < 48 → Value (center a P) (center a (G*Q)) 22 512 i v → v = 0
  leading : ¬ Value (center a P) (center a Q) 22 512 48 0

omit [CharZero K] [IsAlgClosed K] in
theorem nested (hm : slide A P = U) (hu : Bound (inward 3 1) U (-((3:ℤ)*↑m)))
    (hn : slide B (focus 3 1 m U) = R)
    (hr : Bound (inward 4 3) R (-((4:ℤ)*↑n))) :
    x K^(3*(3*m)+4*n) ∣ zoom 13 3 (slide (trail A B) P) := by
  have he (G : Plane K) : zoom 13 3 G = zoom 4 3 (zoom 3 1 G) := by
    simp only [zoom,subst_subst,subst_x,subst_y,map_mul,map_pow,pow_one,← pow_mul,← mul_assoc,
      ← pow_add]
  rw [he,trail_slide,hm]
  replace hu : Bound (inward 3 1) U (-↑(3*m:ℕ)) := by simpa using hu
  replace hr : Bound (inward 4 3) R (-↑(4*n:ℕ)) := by simpa using hr
  have hu' : zoom 3 1 U = x K^(3*m)*focus 3 1 m U := by
    rw [zoom_eq hu,focus,Nat.cast_mul]
  rw [hu',map_mul,map_pow,slide_x,hn,map_mul,map_pow,show zoom 4 3 (x K) = x K^3 from subst_x ..,
    ← pow_mul,zoom_eq hr,pow_add,← mul_assoc (x K ^ _)]
  exact dvd_mul_right _ _

theorem build_site (hp : Move P Q U V a A) (h : Fork U V H w)
    (hq : Move (focus 3 1 22 U) (focus 3 1 33 V) R S w B)
    (t : Tie R S 2 3 8 4 3) : Site P Q a (trail A B) := by
  refine ⟨trail_root hp.root B,nested hp.first h.tie.first hq.first t.first,
    nested hp.second h.tie.second hq.second t.second,?_,?_,?_⟩
  · intro G i v hi hv
    have hu := hp.read (by decide) hv
    rw [map_mul,hp.second] at hu
    have hg : zoom 3 1 (slide A (moveY (trail A B)*G)) =
        x K^3*(moveY B*zoom 3 1 (slide A G)) := by
      rw [map_mul,map_mul,trail_zoom,mul_assoc]
    by_contra hn
    have he := hu.zoom_min hn (by decide) h.tie.ap h.tie.bp h.tie.first
      (show x K^(99+3) ∣ _ from ⟨_,h.change hg⟩) (by decide)
    have hh := h.read (j := i-39) hg (by decide) (by omega) (by omega) hu
    have hw := hq.read (by decide) hh
    rw [map_mul,hq.second,map_mul,moveY,map_sub,slide_y,slide_along,add_sub_cancel_right] at hw
    have hl := hw.zoom_min hn (by decide) t.ap t.bp t.first
      (n := 4+4*(3*8)) (by
        have hs := t.second
        rw [← Nat.cast_mul] at hs
        rw [map_mul,map_mul,show zoom 4 3 (y K) = x K^4*y K from subst_y ..,zoom_eq hs,pow_add]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)) (by decide)
    omega
  · intro G i v hi hv
    have hu := hp.read (by decide) hv
    rw [map_mul,hp.second] at hu
    exact h.early hi hu
  · intro hv
    have hu := hp.read (by decide) hv
    rw [hp.second] at hu
    exact h.nonzero hu

theorem Scene.site (h : Scene P Q f J z) (ha : f.rootMultiplicity a = 11) :
    ∃ A, Site P Q a A := by
  obtain ⟨U,V,H,w,path,hf⟩ := h.fork ha
  obtain ⟨A,hp⟩ := move path
  obtain ⟨R,S,path',_,t⟩ := hf.terminal
  obtain ⟨B,hq⟩ := move path'
  exact ⟨_,build_site hp hf hq t⟩

end J2.DoubleOctuple
