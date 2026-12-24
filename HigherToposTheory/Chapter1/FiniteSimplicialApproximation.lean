module

public import HigherToposTheory.Chapter1.PosetRealizationGeometry
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Finite simplicial approximation via iterated barycentric subdivision

For any continuous map `f : Realize K₀ → Realize K₁` between finite barycentric
simplicial carriers, iterated barycentric subdivision shrinks cell diameters
geometrically by `(1 - 1 / (|X| + 1))^n`. Combining Mathlib's Lebesgue number
lemma on open vertex stars, the layer-decomposition homeomorphism
`nerveBaryHomeo : |nerve (Faces K)| ≃ₜ Realize K`, and the straight-line homotopy
for non-injective vertex maps (`realizedComparison`), this produces a concrete
finite subdivision and a monotone map of nonempty face posets whose realized nerve
map is homotopic to `f` after the subdivision homeomorphism.

This supplies the simplicial approximation step for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67).
-/

@[expose] public section

open CategoryTheory Convexity Metric Set SSet
open scoped Classical unitInterval

universe u v w

namespace HigherToposTheory
namespace FiniteSimplicialApproximation

namespace StarRealization

noncomputable section

variable {V W X : Type*} [MetricSpace X]

abbrev Simplex (V : Type*) := StdSimplex ℝ V

def carrier (L : Set (Finset W)) : Set (Simplex W) :=
  {p : Simplex W | ∃ τ ∈ L, p.weights.support ⊆ τ}

abbrev Realize (L : Set (Finset W)) := ↥(carrier L)

variable {L : Set (Finset W)}

def rel {X : Type*} (f : X → Realize L) (b : X → Simplex V) (g : V → W) : Prop :=
  ∀ x v, v ∈ (b x).weights.support → g v ∈ (f x).val.weights.support

theorem radius [CompactSpace X] (f : C(X, Realize L)) :
    ∃ δ > (0 : ℝ), ∃ c : X → W, ∀ x y, dist y x < δ → c x ∈ (f y).val.weights.support := by
  let U : W → Set X := fun i => {x | 0 < (f x).val.weights i}
  have hU (i : W) : IsOpen (U i) :=
    isOpen_lt continuous_const ((StdSimplex.continuous_weights_apply ℝ i).comp
      (continuous_subtype_val.comp f.continuous))
  have hc : univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, hi⟩ := (f x).val.support_weights_nonempty
    exact mem_iUnion.mpr
      ⟨i, lt_of_le_of_ne ((f x).val.nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))⟩
  obtain ⟨δ, hδ, hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hc
  choose c hh using (fun x : X => hd x (mem_univ x))
  refine ⟨δ, hδ, c, fun x y hy => ?_⟩
  exact Finsupp.mem_support_iff.mpr ((hh x hy : 0 < (f y).val.weights (c x)).ne')

theorem labels [CompactSpace X] (f : C(X, Realize L)) :
    ∃ δ > (0 : ℝ), ∃ c : X → W, ∀ (p : V → X) (b : X → Simplex V),
      (∀ x v, v ∈ (b x).weights.support → dist x (p v) < δ) →
      rel f b (c ∘ p) := by
  obtain ⟨δ, hδ, c, h⟩ := radius f
  exact ⟨δ, hδ, c, fun p b hb x v hv => h (p v) x (hb x v hv)⟩

theorem support_map_le {x : Simplex V} {y : Simplex W} (g : V → W)
    (hg : ∀ v ∈ x.weights.support, g v ∈ y.weights.support) :
    (x.map g).weights.support ⊆ y.weights.support := by
  classical
  intro w hw
  obtain ⟨v, hv, rfl⟩ :=
    Finset.mem_image.mp ((Finsupp.mapDomain_support (f := g) (s := x.weights)) hw)
  exact hg v hv

theorem approx_mem (f : C(X, Realize L)) (b : C(X, Simplex V)) (g : V → W)
    (h : rel f b g) (x : X) : (b x).map g ∈ carrier L := by
  obtain ⟨τ, hτ, hsub⟩ := (f x).property
  exact ⟨τ, hτ, (support_map_le g (h x)).trans hsub⟩

variable [Finite W]

def approx (f : C(X, Realize L)) (b : C(X, Simplex V)) (g : V → W) (h : rel f b g) :
    C(X, Realize L) :=
  ⟨fun x => ⟨(b x).map g, approx_mem f b g h x⟩,
    Continuous.subtype_mk ((StdSimplex.continuous_map ℝ g).comp b.continuous) _⟩

def mix (t : unitInterval) (a b : Simplex W) : Simplex W :=
  convexCombPair (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _) a b

omit [Finite W] in
theorem mix_weights (t : unitInterval) (a b : Simplex W) (j : W) :
    (mix t a b).weights j = (1 - t.val) * a.weights j + t.val * b.weights j := by
  simp [mix, StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply]

omit [Finite W] in
theorem mix_term {a b : Simplex W} (h : b.weights.support ⊆ a.weights.support)
    (t : unitInterval) :
    (mix t a b).weights.support ⊆ a.weights.support := by
  intro i hi
  by_contra hn
  have ha := Finsupp.notMem_support_iff.mp hn
  have hb := Finsupp.notMem_support_iff.mp (fun hbi => hn (h hbi))
  exact (Finsupp.mem_support_iff.mp hi) (by rw [mix_weights, ha, hb]; ring)

def straight (f : C(X, Realize L)) (b : C(X, Simplex V)) (g : V → W) (h : rel f b g) :
    f.Homotopy (approx f b g h) where
  toFun z := ⟨mix z.1 (f z.2).val ((b z.2).map g), by
    obtain ⟨τ, hτ, hsub⟩ := (f z.2).property
    exact ⟨τ, hτ, (mix_term (support_map_le g (h z.2)) z.1).trans hsub⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ W).continuous_iff]
    apply continuous_pi
    intro j
    change Continuous (fun z : unitInterval × X => (mix z.1 (f z.2).val ((b z.2).map g)).weights j)
    simp only [mix_weights]
    have ha := ((StdSimplex.continuous_weights_apply ℝ j).comp
      (continuous_subtype_val.comp f.continuous)).comp (continuous_snd (X := unitInterval))
    have hb := ((StdSimplex.continuous_weights_apply ℝ j).comp
      ((StdSimplex.continuous_map ℝ g).comp b.continuous)).comp (continuous_snd (X := unitInterval))
    have ht : Continuous (fun z : unitInterval × X => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul ha).add (ht.mul hb)
  map_zero_left x := by
    apply Subtype.ext; apply StdSimplex.ext; ext i
    change (mix 0 (f x).val ((b x).map g)).weights i = _
    simp [mix_weights]
  map_one_left x := by
    apply Subtype.ext; apply StdSimplex.ext; ext i
    change (mix 1 (f x).val ((b x).map g)).weights i = ((b x).map g).weights i
    simp [mix_weights]

theorem straight_fixed (f : C(X, Realize L)) (b : C(X, Simplex V)) (g : V → W) (h : rel f b g)
    (x : X) (hx : (f x).val = (b x).map g) (t : unitInterval) :
    straight f b g h (t, x) = f x := by
  apply Subtype.ext; apply StdSimplex.ext; ext i
  change (mix t (f x).val ((b x).map g)).weights i = (f x).val.weights i
  rw [mix_weights, ← hx]; ring

def center [Fintype V] [DecidableEq V] (faceV : Finset V) (hne : faceV.Nonempty) : Simplex V where
  weights :=
    Finsupp.equivFunOnFinite.symm (fun v => if v ∈ faceV then ((faceV.card : ℝ)⁻¹) else 0)
  nonneg v := by change 0 ≤ if v ∈ faceV then ((faceV.card : ℝ)⁻¹) else 0; split_ifs <;> positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ v : V, if v ∈ faceV then ((faceV.card : ℝ)⁻¹) else 0) = 1
    simp [Finset.sum_ite_mem, Finset.card_ne_zero.mpr hne]

theorem center_support [Fintype V] [DecidableEq V] (faceV : Finset V) (hne : faceV.Nonempty) :
    (center faceV hne).weights.support = faceV := by
  ext i
  simp only [Finsupp.mem_support_iff]
  change (if i ∈ faceV then ((faceV.card : ℝ)⁻¹) else 0) ≠ 0 ↔ i ∈ faceV
  by_cases hi : i ∈ faceV <;> simp [hi, Finset.card_ne_zero.mpr hne]

def coords {K : Set (Finset V)} (e : Realize K ≃ₜ X) : C(X, Simplex V) :=
  ⟨fun x => (e.symm x).val, continuous_subtype_val.comp e.symm.continuous⟩

omit [Finite W] in
theorem face_map [Fintype V] [DecidableEq W] {K : Set (Finset V)} (e : Realize K ≃ₜ X)
    (f : C(X, Realize L)) (g : V → W) (hg : rel f (coords e) g) :
    ∀ faceV ∈ K, faceV.Nonempty → ∃ τ ∈ L, faceV.image g ⊆ τ := by
  classical
  intro faceV hfaceV hne
  let a : Realize K := ⟨center faceV hne, faceV, hfaceV, (center_support faceV hne).le⟩
  obtain ⟨τ, hτ, hsub⟩ := (f (e a)).property
  refine ⟨τ, hτ, ?_⟩
  rintro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  apply hsub; apply hg
  change v ∈ (e.symm (e a)).val.weights.support
  rw [e.symm_apply_apply]
  exact (center_support faceV hne).symm ▸ hv

theorem approximation [CompactSpace X] [DecidableEq W] (f : C(X, Realize L)) :
    ∃ δ > (0 : ℝ), ∀ (V : Type u) [Fintype V] (K : Set (Finset V))
      (e : Realize K ≃ₜ X) (p : V → X),
      (∀ x v, v ∈ (coords e x).weights.support → dist x (p v) < δ) →
      ∃ g : V → W, ∃ hg : rel f (coords e) g,
        (∀ s ∈ K, s.Nonempty → ∃ τ ∈ L, s.image g ⊆ τ) ∧
          Nonempty (f.Homotopy (approx f (coords e) g hg)) := by
  obtain ⟨δ, hδ, c, hc⟩ := radius f
  refine ⟨δ, hδ, ?_⟩
  intro V _ K e p hp
  let g := c ∘ p
  have hg : rel f (coords e) g := fun x v hv => hc (p v) x (hp x v hv)
  exact ⟨g, hg, face_map e f g hg, ⟨straight f (coords e) g hg⟩⟩

section Mesh

variable (K : Set (Finset V)) (e : Realize K ≃ₜ X)

def geometricFace (s : Finset V) : Set X := e '' {a | a.val.weights.support ⊆ s}

def vertex (hv : ∀ v : V, ∃ s ∈ K, v ∈ s) (v : V) : Realize K :=
  ⟨StdSimplex.single v, by
    obtain ⟨s, hs, hit⟩ := hv v
    exact ⟨s, hs, by simpa using hit⟩⟩

theorem star_small_of_mesh [CompactSpace X] {δ : ℝ}
    (hv : ∀ v : V, ∃ s ∈ K, v ∈ s)
    (hd : ∀ s ∈ K, Metric.diam (geometricFace K e s) < δ)
    (x : X) (v : V) (hx : v ∈ (coords e x).weights.support) :
    dist x (e (vertex K hv v)) < δ := by
  obtain ⟨s, hs, hsub⟩ := (e.symm x).property
  have hxs : x ∈ geometricFace K e s := ⟨e.symm x, hsub, e.apply_symm_apply _⟩
  have hvs : e (vertex K hv v) ∈ geometricFace K e s := by
    refine ⟨vertex K hv v, ?_, rfl⟩
    change (StdSimplex.single (R := ℝ) v).weights.support ⊆ s
    simpa using hsub hx
  exact (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hxs hvs).trans_lt (hd s hs)

end Mesh

theorem approximation_of_geometric_mesh [CompactSpace X] [DecidableEq W]
    (f : C(X, Realize L)) : ∃ δ > (0 : ℝ),
    ∀ (V : Type w) [Fintype V] (K : Set (Finset V)) (e : Realize K ≃ₜ X),
      (∀ v : V, ∃ s ∈ K, v ∈ s) →
      (∀ s ∈ K, Metric.diam (geometricFace K e s) < δ) →
      ∃ g : V → W, ∃ hg : rel f (coords e) g,
        (∀ s ∈ K, s.Nonempty → ∃ τ ∈ L, s.image g ⊆ τ) ∧
          Nonempty (f.Homotopy (approx f (coords e) g hg)) := by
  obtain ⟨δ, hδ, go⟩ := approximation.{w, _, _} f
  refine ⟨δ, hδ, ?_⟩
  intro V _ K e hv hm
  exact go V K e (fun v => e (vertex K hv v)) (star_small_of_mesh K e hv hm)

end
end StarRealization

namespace FaceComparison

open StarRealization PosetRealizationGeometry

noncomputable section

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

abbrev Faces (K : Set (Finset V)) := {s : Finset V // s.Nonempty ∧ ∃ t ∈ K, s ⊆ t}

abbrev Poly (K : Set (Finset V)) :=
  {x : Simplex (Faces K) // IsChain (· < ·) (x.weights.support : Set (Faces K))}

variable {K : Set (Finset V)} {L : Set (Finset W)}

def coeff (a : Faces K) : Simplex V := center a.val a.property.1

theorem outer_coeff {A B : Type*} [Fintype A] (x : Simplex A) (c : A → Simplex B) (j : B) :
    (iConvexComb x c).weights j = ∑ i : A, x.weights i * (c i).weights j := by
  classical
  simp [iConvexComb, StdSimplex.weights_sConvexComb, Finsupp.sum_mapDomain_index,
    add_smul, Finsupp.sum_fintype, Finsupp.finsetSum_apply, Finsupp.smul_apply]

theorem affine_cont {A B : Type*} [Fintype A] [Finite B] (c : A → Simplex B) :
    Continuous (fun x : Simplex A => iConvexComb x c) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous_iff]
  apply continuous_pi
  intro j
  change Continuous (fun x : Simplex A => (iConvexComb x c).weights j)
  simp only [outer_coeff]
  fun_prop

theorem support_sub {A B : Type*} [Fintype A] {x : Simplex A} {c : A → Simplex B} {s : Finset B}
    (h : ∀ i ∈ x.weights.support, (c i).weights.support ⊆ s) :
    (iConvexComb x c).weights.support ⊆ s := by
  classical
  intro j hj
  by_contra hn
  apply Finsupp.mem_support_iff.mp hj
  rw [outer_coeff]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ x.weights.support
  · simp [Finsupp.notMem_support_iff.mp (fun hji => hn (h i hi hji))]
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem topFace (x : Poly K) :
    ∃ a ∈ x.val.weights.support, ∀ b ∈ x.val.weights.support, b ≤ a := by
  classical
  let A := (x.val.weights.support : Set (Faces K))
  let _ : LinearOrder A := x.property.linearOrder
  let _ : Fintype A := Fintype.ofFinite _
  have : Nonempty A := x.val.support_weights_nonempty.to_subtype
  let a := Finset.univ.max' (Finset.univ_nonempty : (Finset.univ : Finset A).Nonempty)
  exact ⟨a.val, a.property, fun b hb => Finset.le_max' _ (⟨b, hb⟩ : A) (Finset.mem_univ _)⟩

def bary (x : Poly K) : Realize K :=
  ⟨iConvexComb x.val coeff, by
    classical
    obtain ⟨a, _, ha⟩ := topFace x
    obtain ⟨t, ht, ha'⟩ := a.property.2
    exact ⟨t, ht, support_sub (fun i hi => by
      rw [coeff, center_support]; exact (show i.val ⊆ a.val from ha i hi).trans ha')⟩⟩

theorem bary_cont : Continuous (bary (K := K)) := by
  classical
  exact Continuous.subtype_mk ((affine_cont coeff).comp continuous_subtype_val) _

def SimpMap (g : V → W) : Prop := ∀ t ∈ K, t.Nonempty → ∃ u ∈ L, t.image g ⊆ u

variable (g : V → W) (hg : SimpMap (K := K) (L := L) g)

def imageFace : Faces K →o Faces L where
  toFun a := ⟨a.val.image g, a.property.1.image _, by
    obtain ⟨t, ht, hsub⟩ := a.property.2
    obtain ⟨u, hu, htub⟩ := hg t ht (a.property.1.mono hsub)
    exact ⟨u, hu, (Finset.image_subset_image hsub).trans htub⟩⟩
  monotone' := fun _ _ h => Finset.image_subset_image h

theorem img_support {A B : Type*} (x : Simplex A) (m : A → B) {b : B}
    (hb : b ∈ (x.map m).weights.support) :
    ∃ a ∈ x.weights.support, m a = b := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support (f := m) (s := x.weights) hb)

def onPoly (x : Poly K) : Poly L :=
  ⟨x.val.map (imageFace g hg), by
    intro a ha b hb hn
    obtain ⟨i, hi, rfl⟩ := img_support _ _ ha
    obtain ⟨j, hj, rfl⟩ := img_support _ _ hb
    rcases x.property hi hj (fun h => hn (congrArg (imageFace g hg) h)) with h | h
    · exact .inl (((imageFace g hg).monotone h.le).lt_of_ne hn)
    · exact .inr (((imageFace g hg).monotone h.le).lt_of_ne hn.symm)⟩

omit [Fintype V] [Fintype W] [DecidableEq V] in
theorem poly_cont : Continuous (onPoly g hg) :=
  Continuous.subtype_mk ((StdSimplex.continuous_map ℝ (imageFace g hg)).comp continuous_subtype_val) _

def onOriginal (x : Realize K) : Realize L :=
  ⟨x.val.map g, by
    obtain ⟨t, ht, hsub⟩ := x.property
    obtain ⟨u, hu, hub⟩ := hg t ht (x.val.support_weights_nonempty.mono hsub)
    refine ⟨u, hu, ?_⟩
    intro j hj
    obtain ⟨i, hi, rfl⟩ := img_support _ _ hj
    exact hub (Finset.mem_image_of_mem _ (hsub hi))⟩

omit [Fintype V] [Fintype W] [DecidableEq V] in
theorem original_cont : Continuous (onOriginal g hg) :=
  Continuous.subtype_mk ((StdSimplex.continuous_map ℝ g).comp continuous_subtype_val) _

def left : C(Poly K, Realize L) :=
  ⟨fun x => onOriginal g hg (bary x), (original_cont g hg).comp bary_cont⟩

def right : C(Poly K, Realize L) :=
  ⟨fun x => bary (onPoly g hg x), bary_cont.comp (poly_cont g hg)⟩

theorem common (x : Poly K) :
    ∃ u ∈ L, ((left g hg x).val.weights.support ⊆ u) ∧
      ((right g hg x).val.weights.support ⊆ u) := by
  classical
  obtain ⟨a, _, ha⟩ := topFace x
  obtain ⟨t, ht, hsub⟩ := a.property.2
  obtain ⟨u, hu, hub⟩ := hg t ht (a.property.1.mono hsub)
  refine ⟨u, hu, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := img_support (bary x).val g hj
    apply hub; apply Finset.mem_image_of_mem; apply hsub
    apply support_sub (x := x.val) (c := coeff) _ hi
    intro b hb; rw [coeff, center_support]; exact ha b hb
  · apply support_sub (x := (onPoly g hg x).val) (c := coeff)
    intro b hb
    obtain ⟨i, hi, rfl⟩ := img_support _ (imageFace g hg) hb
    rw [coeff, center_support]
    exact (Finset.image_subset_image ((show i.val ⊆ a.val from ha i hi).trans hsub)).trans hub

def comparison : (left g hg).Homotopy (right g hg) where
  toFun z := ⟨mix z.1 (left g hg z.2).val (right g hg z.2).val, by
    obtain ⟨u, hu, hl, hr⟩ := common g hg z.2
    refine ⟨u, hu, ?_⟩
    intro i hi
    by_contra hn
    apply Finsupp.mem_support_iff.mp hi
    rw [mix_weights, Finsupp.notMem_support_iff.mp (fun h => hn (hl h)),
      Finsupp.notMem_support_iff.mp (fun h => hn (hr h))]
    ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ W).continuous_iff]
    apply continuous_pi
    intro j
    change Continuous (fun z : unitInterval × Poly K =>
      (mix z.1 (left g hg z.2).val (right g hg z.2).val).weights j)
    simp only [mix_weights]
    have h (c : C(Poly K, Realize L)) := ((StdSimplex.continuous_weights_apply ℝ j).comp
      (continuous_subtype_val.comp c.continuous)).comp (continuous_snd (X := unitInterval))
    have ht : Continuous (fun z : unitInterval × Poly K => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (h _)).add (ht.mul (h _))
  map_zero_left x := by
    apply Subtype.ext; apply StdSimplex.ext; ext i
    change (mix 0 _ _).weights i = _
    simp [mix_weights]
  map_one_left x := by
    apply Subtype.ext; apply StdSimplex.ext; ext i
    change (mix 1 _ _).weights i = _
    simp [mix_weights]

theorem comparison_fixed (x : Poly K) (h : left g hg x = right g hg x) (t : unitInterval) :
    comparison g hg (t, x) = left g hg x := by
  apply Subtype.ext; apply StdSimplex.ext; ext i
  change (mix t (left g hg x).val (right g hg x).val).weights i = _
  rw [mix_weights, ← h]
  ring

def point (a : Faces K) : Poly K := ⟨StdSimplex.single a, by simp⟩

omit [Fintype W] in
theorem left_pt (a : Faces K) : (left g hg (point a)).val = (coeff a).map g := by
  change (iConvexComb (StdSimplex.single a) coeff).map g = _
  simp

omit [Fintype V] [DecidableEq V] in
theorem right_pt (a : Faces K) : (right g hg (point a)).val = coeff (imageFace g hg a) := by
  change iConvexComb ((StdSimplex.single a).map _) coeff = _
  simp

def baryN : C(toTop.obj (CategoryTheory.nerve (Faces K)), Realize K) :=
  ⟨fun z => bary (nerveHomeo z), bary_cont.comp nerveHomeo.continuous⟩

section Actual

variable {U : Type u} [Fintype U] [DecidableEq U] {M : Set (Finset U)}
variable (m : V → U) (hm : SimpMap (K := K) (L := M) m)

def realizedComparison :
    ((⟨onOriginal m hm, original_cont m hm⟩ : C(Realize K, Realize M)).comp baryN).Homotopy
      ((baryN (K := M)).comp (toTop.map (nerveMap (imageFace m hm).monotone.functor)).hom) := by
  let E : C(toTop.obj (nerve (Faces K)), Poly K) := ⟨nerveHomeo, nerveHomeo.continuous⟩
  let h := (comparison m hm).compContinuousMap E
  have e : (right m hm).comp E =
      (baryN (K := M)).comp (toTop.map (nerveMap (imageFace m hm).monotone.functor)).hom := by
    apply ContinuousMap.ext
    intro x
    change bary (onPoly m hm (nerveHomeo x)) =
      bary (nerveHomeo (toTop.map (nerveMap (imageFace m hm).monotone.functor) x))
    rw [nerveHomeo_natural]; rfl
  rw [← e]
  exact h

end Actual

end
end FaceComparison

namespace Layers

open StarRealization FaceComparison PosetRealizationGeometry

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]

abbrev F (K : Set (Finset V)) := {s : Finset V // s.Nonempty ∧ ∃ t ∈ K, s ⊆ t}

variable {K : Set (Finset V)}

def pos {A : Type*} [Fintype A] (c : A → ℝ) : Finset A :=
  Finset.univ.filter (fun a => 0 < c a)

@[simp] theorem mem_pos {A : Type*} [Fintype A] {c : A → ℝ} {a : A} :
    a ∈ pos c ↔ 0 < c a := by simp [pos]

def term (c : F K → ℝ) (i : V) (a : F K) : ℝ := if i ∈ a.val then c a else 0
def val (c : F K → ℝ) (i : V) : ℝ := ∑ a, term c i a

structure Rep (c : F K → ℝ) (p : V → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ c a
  chain : IsChain (· < ·) (pos c : Set (F K))
  eqn : ∀ i, val c i = p i
  supported : ∀ a ∈ pos c, a.val ⊆ pos p

theorem construct (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hK : ∃ t ∈ K, pos p ⊆ t) :
    ∃ c : F K → ℝ, Rep c p := by
  classical
  suffices ∀ (U : Finset V) (p : V → ℝ), (∀ i, 0 ≤ p i) → pos p = U → (∃ t ∈ K, U ⊆ t) →
      ∃ c : F K → ℝ, Rep c p from this (pos p) p hp rfl hK
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro p hp hU hK
    by_cases hne : U.Nonempty
    · let M := U.image p
      let m := M.min' (hne.image _)
      obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp (M.min'_mem (hne.image _))
      have hm : 0 < m := by change 0 < M.min' _; rw [← hv']; exact mem_pos.mp (hU ▸ hv)
      have hmin (i : V) (hi : i ∈ U) : m ≤ p i := M.min'_le _ (Finset.mem_image_of_mem _ hi)
      let q (i : V) := if i ∈ U then p i - m else 0
      have hq (i : V) : 0 ≤ q i := by by_cases h : i ∈ U <;> simp [q, h, hmin]
      have hsub : pos q ⊆ U := by
        intro i hi; by_contra hh
        have := mem_pos.mp hi
        simp [q, hh] at this
      have hlt : pos q ⊂ U :=
        (Finset.ssubset_iff_of_subset hsub).mpr ⟨v, hv, by simp [q, hv, hv', m]⟩
      have ⟨aU, haU, hat⟩ := hK
      obtain ⟨c, hc⟩ := ih (pos q) hlt q hq rfl ⟨aU, haU, hsub.trans hat⟩
      let top : F K := ⟨U, hne, aU, haU, hat⟩
      let c' (a : F K) := c a + (if a = top then m else 0)
      have hpos : pos c' = insert top (pos c) := by
        ext a; by_cases h : a = top
        · subst a; simp [c', add_pos_of_nonneg_of_pos (hc.nonneg top) hm]
        · simp [c', h]
      refine ⟨c', ⟨fun a => add_nonneg (hc.nonneg a) (by split <;> positivity), ?_, ?_, ?_⟩⟩
      · intro a ha b hb hab
        change a ∈ pos c' at ha
        change b ∈ pos c' at hb
        rw [hpos, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact .inr ((show b ≤ top from (hc.supported b hb).trans hsub).lt_of_ne hab.symm)
        · exact .inl ((show a ≤ top from (hc.supported a ha).trans hsub).lt_of_ne hab)
        · exact hc.chain ha hb hab
      · intro i
        have eq : val c' i = val c i + (if i ∈ U then m else 0) := by
          unfold val
          let d (a : F K) : ℝ := if a = top then (if i ∈ U then m else 0) else 0
          have hsum : ∑ a, d a = (if i ∈ U then m else 0) := by simp [d]
          rw [← hsum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a = top
          · subst a; by_cases k : i ∈ U <;> simp [term, c', d, top, k]
          · by_cases k : i ∈ a.val <;> simp [term, c', d, h, k]
        rw [eq, hc.eqn]
        by_cases h : i ∈ U
        · simp [q, h]
        · have hn : ¬ 0 < p i := by simpa [← hU] using h
          simp [q, h, le_antisymm (le_of_not_gt hn) (hp i)]
      · intro a ha; rw [hpos, Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact hU ▸ Finset.Subset.rfl
        · exact hU ▸ (hc.supported a ha).trans hsub
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨fun _ => 0, ⟨fun _ => by simp, by simp [pos], ?_, by simp [pos]⟩⟩
      intro i; have hn : ¬ 0 < p i := by
        intro h; have hi := hU ▸ mem_pos.mpr h; simp [he] at hi
      simp [val, term, le_antisymm (le_of_not_gt hn) (hp i)]

theorem separates {c : F K → ℝ} {p : V → ℝ} (hc : Rep c p) (a : F K) (ha : a ∈ pos c)
    {i j : V} (hi : i ∈ a.val) (hj : j ∉ a.val) : p j < p i := by
  rw [← hc.eqn j, ← hc.eqn i]
  apply Finset.sum_lt_sum
  · intro b _
    by_cases hbj : j ∈ b.val
    · by_cases hb : 0 < c b
      · have hba : ¬ b ≤ a := fun k => hj (k hbj)
        have hab : a < b := by
          rcases hc.chain ha (mem_pos.mpr hb) (fun h => hba h.ge) with h | h
          · exact h
          · exact (hba h.le).elim
        simp [term, hbj, show i ∈ b.val from hab.le hi]
      · simp [term, le_antisymm (le_of_not_gt hb) (hc.nonneg b)]
    · by_cases hh : i ∈ b.val <;> simp [term, hbj, hh, hc.nonneg]
  · exact ⟨a, Finset.mem_univ _, by simpa [term, hi, hj] using mem_pos.mp ha⟩

theorem compatible {c d : F K → ℝ} {p : V → ℝ} (hc : Rep c p) (hd : Rep d p)
    {a b : F K} (ha : 0 < c a) (hb : 0 < d b) : a ≤ b ∨ b ≤ a := by
  by_contra h
  rw [not_or] at h
  obtain ⟨i, hi, hib⟩ := Finset.not_subset.mp h.1
  obtain ⟨j, hj, hja⟩ := Finset.not_subset.mp h.2
  exact (separates hc _ (mem_pos.mpr ha) hi hja).not_gt (separates hd _ (mem_pos.mpr hb) hj hib)

theorem unique {c d : F K → ℝ} {p : V → ℝ} (hc : Rep c p) (hd : Rep d p) : c = d := by
  classical
  by_contra hn
  let S := Finset.univ.filter (fun a : F K => c a ≠ d a)
  have memS (a : F K) : a ∈ S ↔ c a ≠ d a := by simp [S]
  have hne : S.Nonempty := by
    by_contra h; apply hn; funext a; by_contra hv; exact h ⟨a, (memS _).mpr hv⟩
  have active {a : F K} (h : a ∈ S) : 0 < c a ∨ 0 < d a := by
    have := (memS a).mp h; have := hc.nonneg a; have := hd.nonneg a; grind
  have chain {a b : F K} (ha : a ∈ S) (hb : b ∈ S) : a ≤ b ∨ b ≤ a := by
    rcases active ha with h | h <;> rcases active hb with k | k
    · exact compatible hc hc h k
    · exact compatible hc hd h k
    · exact compatible hd hc h k
    · exact compatible hd hd h k
  have maxLe {T : Finset (F K)} (hne : T.Nonempty) (hTS : T ⊆ S) :
      ∃ a ∈ T, ∀ b ∈ T, b ≤ a := by
    obtain ⟨a, ha, hm⟩ := T.exists_max_image (fun b => b.val.card) hne
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases chain (hTS hb) (hTS ha) with k | k
    · exact k
    · by_contra hn
      exact (Nat.not_lt_of_ge (hm b hb))
        (Finset.card_lt_card (show a.val ⊂ b.val from lt_of_le_not_ge k hn))
  obtain ⟨a, ha, hm⟩ := maxLe hne Finset.Subset.rfl
  let T := S.erase a
  have clean : ∃ i ∈ a.val, ∀ b ∈ T, i ∉ b.val := by
    by_cases ht : T.Nonempty
    · obtain ⟨b, hb, hbm⟩ := maxLe ht (Finset.erase_subset _ _)
      have hba := Finset.mem_erase.mp hb
      have k : b < a := (hm b hba.2).lt_of_ne hba.1
      obtain ⟨i, hi, hout⟩ :=
        (Finset.ssubset_iff_of_subset (show b.val ⊆ a.val from k.le)).mp k
      exact ⟨i, hi, fun w hw hiw => hout (hbm w hw hiw)⟩
    · obtain ⟨i, hi⟩ := a.property.1
      exact ⟨i, hi, fun b hb => (ht ⟨b, hb⟩).elim⟩
  obtain ⟨i, hi, hex⟩ := clean
  have same (b : F K) (hb : b ≠ a) : term c i b = term d i b := by
    by_cases h : b ∈ S
    · simp [term, hex b (Finset.mem_erase.mpr ⟨hb, h⟩)]
    · have h' : c b = d b := not_not.mp (fun hd' => h ((memS b).mpr hd'))
      simp [term, h']
  have he : val c i = val d i := (hc.eqn i).trans (hd.eqn i).symm
  unfold val at he
  rw [← Finset.sum_erase_add _ (term c i) (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (term d i) (Finset.mem_univ a)] at he
  have hh := Finset.sum_congr (s₁ := Finset.univ.erase a) rfl
    (fun b hb => same b (Finset.mem_erase.mp hb).1)
  rw [hh] at he
  exact (memS a |>.mp ha) (by simpa [term, hi] using add_left_cancel he)

theorem positive_of {c : F K → ℝ} (hc : ∀ a, 0 ≤ c a) {a : F K} (ha : 0 < c a)
    {i : V} (hi : i ∈ a.val) : 0 < val c i := by
  apply Finset.sum_pos'
  · intro b _; by_cases h : i ∈ b.val <;> simp [term, h, hc]
  · exact ⟨a, Finset.mem_univ _, by simpa [term, hi] using ha⟩

theorem total (c : F K → ℝ) : ∑ i, val c i = ∑ a, c a * (a.val.card : ℝ) := by
  classical
  unfold val
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [term, Finset.sum_ite_mem, mul_comm]

theorem support_eq {A : Type*} [Fintype A] (x : Simplex A) :
    pos x.weights = x.weights.support := by
  classical
  ext i; simp only [mem_pos, Finsupp.mem_support_iff]
  exact (x.nonneg i).lt_iff_ne'

def coeffX (x : Poly K) (a : F K) : ℝ := x.val.weights a / a.val.card

omit [Fintype V] [DecidableEq V] in
theorem card_pos (a : F K) : 0 < (a.val.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr a.property.1)

omit [Fintype V] [DecidableEq V] in
theorem coeff_nonneg (x : Poly K) (a : F K) : 0 ≤ coeffX x a :=
  div_nonneg (x.val.nonneg a) (card_pos a).le

theorem positive_coeff (x : Poly K) (a : F K) :
    0 < coeffX x a ↔ a ∈ x.val.weights.support := by
  rw [← support_eq, mem_pos]
  exact div_pos_iff_of_pos_right (card_pos a)

theorem reconstruct (x : Poly K) (i : V) : val (coeffX x) i = (bary x).val.weights i := by
  classical
  change _ = (iConvexComb x.val coeff).weights i
  rw [outer_coeff]
  apply Finset.sum_congr rfl
  intro a _
  change (if i ∈ a.val then x.val.weights a / (a.val.card : ℝ) else 0) =
    x.val.weights a * (if i ∈ a.val then ((a.val.card : ℝ)⁻¹) else 0)
  by_cases h : i ∈ a.val <;> simp [h, div_eq_mul_inv]

theorem reprX (x : Poly K) : Rep (coeffX x) (bary x).val.weights where
  nonneg := coeff_nonneg x
  chain := by
    have h : pos (coeffX x) = x.val.weights.support := by ext a; rw [mem_pos, positive_coeff]
    rw [h]; exact x.property
  eqn := reconstruct x
  supported := by
    intro a ha i hi
    rw [mem_pos, ← reconstruct]
    exact positive_of (coeff_nonneg x) (mem_pos.mp ha) hi

theorem bary_injective : Function.Injective (bary (K := K)) := by
  intro x y h
  have hrep : Rep (coeffX x) (bary y).val.weights := h ▸ reprX x
  have eq := unique hrep (reprX y)
  apply Subtype.ext; apply StdSimplex.ext; ext a
  exact (div_left_inj₀ (card_pos a).ne').mp (congrFun eq a)

theorem bary_surjective : Function.Surjective (bary (K := K)) := by
  classical
  intro y
  obtain ⟨t, ht, hsub⟩ := y.property
  obtain ⟨c, hc⟩ := construct (K := K) y.val.weights (fun i => y.val.nonneg i)
    ⟨t, ht, by rwa [support_eq]⟩
  let w : Simplex (Faces K) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun a : F K => c a * (a.val.card : ℝ))
      nonneg := fun a => mul_nonneg (hc.nonneg a) (card_pos a).le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ a, c a * (a.val.card : ℝ) = 1
        rw [← total]
        simpa only [hc.eqn] using y.val.total_of_fintype }
  have hw : w.weights.support = pos c := by
    ext a
    rw [mem_pos, Finsupp.mem_support_iff]
    change c a * (a.val.card : ℝ) ≠ 0 ↔ 0 < c a
    simp [(card_pos a).ne', lt_iff_le_and_ne, hc.nonneg a, ne_comm]
  let x : Poly K := ⟨w, hw.symm ▸ hc.chain⟩
  refine ⟨x, ?_⟩
  have eq : coeffX x = c := by
    funext a
    change c a * (a.val.card : ℝ) / (a.val.card : ℝ) = c a
    field_simp [(card_pos a).ne']
  apply Subtype.ext; apply StdSimplex.ext; ext i
  rw [← reconstruct, eq, hc.eqn]

/-- Barycentric flattening homeomorphism `Poly K ≃ₜ Realize K`. -/
def baryHomeo : Poly K ≃ₜ Realize K := by
  let _ : (CategoryTheory.nerve (Faces K)).Finite := FinitePosetAttachment.nerveFin
  let _ : CompactSpace (SSet.toTop.obj (CategoryTheory.nerve (Faces K))) :=
    compactSpace_realization _
  let _ : CompactSpace (Poly K) := nerveHomeo.surjective.compactSpace nerveHomeo.continuous
  let _ : T2Space (Simplex V) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).t2Space
  exact (Equiv.ofBijective bary ⟨bary_injective, bary_surjective⟩).toHomeomorphOfContinuousClosed
    bary_cont bary_cont.isClosedMap

theorem baryHomeo_apply (x : Poly K) : baryHomeo x = bary x := rfl

/-- Homeomorphism identifying the realized nerve of the face poset with the carrier. -/
def nerveBaryHomeo : SSet.toTop.obj (CategoryTheory.nerve (Faces K)) ≃ₜ Realize K :=
  nerveHomeo.trans baryHomeo

theorem nerveBaryHomeo_apply (x : SSet.toTop.obj (CategoryTheory.nerve (Faces K))) :
    nerveBaryHomeo x = baryN x := rfl

theorem restrict_face (x : Poly K) (S : Finset V) :
    (baryHomeo x).val.weights.support ⊆ S ↔ ∀ a ∈ x.val.weights.support, a.val ⊆ S := by
  constructor
  · intro h a ha
    have hh := (reprX x).supported a (mem_pos.mpr ((positive_coeff x a).mpr ha))
    rw [support_eq] at hh
    exact hh.trans h
  · intro h; apply support_sub (x := x.val) (c := coeff)
    intro a ha; rw [coeff, center_support]; exact h a ha

theorem inverse_center (a : Faces K) :
    baryHomeo.symm (⟨coeff a, by
      obtain ⟨t, ht, h⟩ := a.property.2
      exact ⟨t, ht, by rw [coeff, center_support]; exact h⟩⟩ : Realize K) = point a := by
  apply baryHomeo.injective
  rw [Homeomorph.apply_symm_apply, baryHomeo_apply]
  apply Subtype.ext; change coeff a = iConvexComb (StdSimplex.single a) coeff
  simp

end
end Layers

namespace Mesh

open Finset StarRealization FaceComparison PosetRealizationGeometry

noncomputable section

variable {V : Type*}

def avg (A : Finset V) (p : V → ℝ) : ℝ := (∑ i ∈ A, p i) / A.card

theorem avg_shift (A : Finset V) (ha : A.Nonempty) (p : V → ℝ) (c : ℝ) :
    (∑ i ∈ A, (p i - c)) = (A.card : ℝ) * (avg A p - c) := by
  have h : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.card_ne_zero
  rw [sum_sub_distrib]
  simp [avg, h, mul_sub, mul_div_cancel₀, mul_comm]

theorem dist_avg {A : Finset V} (ha : A.Nonempty) (p : V → ℝ) {i : V} {R : ℝ}
    (h : ∀ j ∈ A, |p j - p i| ≤ R) : |avg A p - p i| ≤ R := by
  have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hh : |∑ j ∈ A, (p j - p i)| ≤ (A.card : ℝ) * R :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by simp))
  rw [avg_shift _ ha, abs_mul, abs_of_pos hcard] at hh
  exact (mul_le_mul_iff_right₀ hcard).mp hh

theorem nested_bound {A B : Finset V} (ha : A.Nonempty) (hAB : A ⊆ B) (p : V → ℝ)
    {R : ℝ} (h : ∀ i ∈ B, ∀ j ∈ B, |p i - p j| ≤ R) :
    |avg B p - avg A p| ≤ ((B.card : ℝ) - A.card) / B.card * R := by
  classical
  have hb := ha.mono hAB
  have hcard : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hb.card_pos
  let d (i : V) := p i - avg A p
  have hA : ∑ i ∈ A, d i = 0 := by simpa [d] using avg_shift A ha p (avg A p)
  have hB := avg_shift B hb p (avg A p)
  have hsum : ∑ i ∈ B \ A, d i = (B.card : ℝ) * (avg B p - avg A p) := by
    rw [← hB]; change (∑ i ∈ B \ A, d i) = ∑ i ∈ B, d i
    have hh := Finset.sum_sdiff (f := d) hAB; rwa [hA, add_zero] at hh
  have hbd (i) (hi : i ∈ B \ A) : |d i| ≤ R := by
    change |p i - avg A p| ≤ R
    rw [abs_sub_comm]
    exact dist_avg ha _ (fun j hj => h _ (hAB hj) _ (Finset.mem_sdiff.mp hi).1)
  have hh : |∑ i ∈ B \ A, d i| ≤ (((B \ A).card : ℕ) : ℝ) * R :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbd).trans_eq (by simp))
  rw [hsum, abs_mul, abs_of_pos hcard, Finset.card_sdiff_of_subset hAB,
    Nat.cast_sub (Finset.card_le_card hAB)] at hh
  apply (mul_le_mul_iff_right₀ hcard).mp
  calc
    _ ≤ _ := hh
    _ = _ := by field_simp

theorem contraction {A B : Finset V} (ha : A.Nonempty) (hAB : A ⊆ B) (p : V → ℝ)
    {N : ℕ} (hN : B.card ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ B, ∀ j ∈ B, |p i - p j| ≤ R) :
    |avg B p - avg A p| ≤ (1 - 1 / (N : ℝ)) * R := by
  refine (nested_bound ha hAB p h).trans (mul_le_mul_of_nonneg_right ?_ hR)
  have hB : (0 : ℝ) < B.card := Nat.cast_pos.mpr (ha.mono hAB).card_pos
  have hA : (1 : ℝ) ≤ A.card := by exact_mod_cast ha.card_pos
  have hBN : (B.card : ℝ) ≤ N := by exact_mod_cast hN
  have hpos := hB.trans_le hBN
  apply (div_le_iff₀ hB).mpr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hA hpos.le]

variable {X A : Type u} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
variable {K₀ : Set (Finset X)} {K : Set (Finset A)}

def sdK (K : Set (Finset A)) : Set (Finset (Faces K)) :=
  {s | IsChain (· < ·) (s : Set (Faces K))}

def subPoly (K : Set (Finset A)) : Realize (sdK K) ≃ₜ Poly K := by
  let f (x : Realize (sdK K)) : Poly K := ⟨x.val, (chain_carrier _).mpr x.property⟩
  let g (x : Poly K) : Realize (sdK K) := ⟨x.val, (chain_carrier _).mp x.property⟩
  exact { toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          continuous_toFun := continuous_subtype_val.subtype_mk _,
          continuous_invFun := continuous_subtype_val.subtype_mk _ }

def sdHomeo (K : Set (Finset A)) : Realize (sdK K) ≃ₜ Realize K :=
  (subPoly K).trans Layers.baryHomeo

omit [Fintype A] [DecidableEq A] in
theorem sd_single (a : Faces K) : ({a} : Finset _) ∈ sdK K := by simp [sdK]

structure Grid (K₀ : Set (Finset X)) (K : Set (Finset A)) (N : ℕ) (D : ℝ) where
  e : Realize K ≃ₜ Realize K₀
  pt : A → X → ℝ
  coord : ∀ (z : Realize K) (j : X), (e z).val.weights j = ∑ i, z.val.weights i * pt i j
  bound : ∀ t ∈ K, t.card ≤ N
  gap : ∀ t ∈ K, ∀ i ∈ t, ∀ k ∈ t, ∀ j, |pt i j - pt k j| ≤ D

variable {N : ℕ} {D : ℝ}

omit [Fintype X] [DecidableEq X] in
theorem length_bound (G : Grid K₀ K N D) (s : Finset (Faces K)) (hs : s ∈ sdK K) :
    s.card ≤ N := by
  classical
  let card (a : Faces K) := a.val.card
  have hinj : Set.InjOn card (s : Set (Faces K)) := by
    intro a ha b hb h; by_contra hn
    rcases hs ha hb hn with h' | h'
    · exact (Finset.card_lt_card (show a.val ⊂ b.val from h')).ne h
    · exact (Finset.card_lt_card (show b.val ⊂ a.val from h')).ne h.symm
  have sub : s.image card ⊆ Finset.Icc 1 N := by
    rintro _ hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, h⟩ := a.property.2
    exact Finset.mem_Icc.mpr ⟨a.property.1.card_pos, (Finset.card_le_card h).trans (G.bound _ ht)⟩
  simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card sub

theorem eval_sd (x : Poly K) (p : A → ℝ) :
    (∑ i, (bary x).val.weights i * p i) = ∑ a, x.val.weights a * avg a.val p := by
  classical
  change (∑ i, (iConvexComb x.val coeff).weights i * p i) = _
  simp_rw [outer_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  change (∑ i, (if i ∈ a.val then ((a.val.card : ℝ)⁻¹) else 0) * p i) = _
  simp [Finset.sum_ite_mem, Finset.sum_mul, avg, div_eq_mul_inv, mul_comm]

def advance (G : Grid K₀ K N D) (hD : 0 ≤ D) :
    Grid K₀ (sdK K) N ((1 - 1 / (N : ℝ)) * D) where
  e := (sdHomeo K).trans G.e
  pt a j := avg a.val (fun i => G.pt i j)
  coord z j := (G.coord _ j).trans (eval_sd (subPoly K z) (fun i => G.pt i j))
  bound := length_bound G
  gap s hs i hi k hk j := by
    have one (a b : Faces K) (h : a ≤ b) :
        |avg b.val (fun v => G.pt v j) - avg a.val (fun v => G.pt v j)| ≤
          (1 - 1 / (N : ℝ)) * D := by
      obtain ⟨t, ht, hsub⟩ := b.property.2
      exact contraction a.property.1 h _ ((Finset.card_le_card hsub).trans (G.bound t ht)) hD
        (fun v hv w hw => G.gap t ht _ (hsub hv) _ (hsub hw) j)
    by_cases he : i = k
    · subst k; exact one i i le_rfl
    · rcases hs hi hk he with h | h
      · rw [abs_sub_comm]; exact one _ _ h.le
      · exact one _ _ h.le

def initial (K₀ : Set (Finset X)) : Grid K₀ K₀ (Fintype.card X + 1) 1 where
  e := Homeomorph.refl _
  pt i j := if i = j then 1 else 0
  coord z j := by simp
  bound s _ := (Finset.card_le_univ s).trans (Nat.le_succ _)
  gap t ht i hi k hk j := by by_cases h : i = j <;> by_cases h' : k = j <;> simp [h, h']

def rate (X : Type u) [Fintype X] : ℝ := 1 - 1 / ((Fintype.card X + 1 : ℕ) : ℝ)

omit [DecidableEq X] in
theorem rate_nonneg : 0 ≤ rate X := by
  simp only [rate, Nat.cast_add, Nat.cast_one]
  have h : 1 ≤ (Fintype.card X : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))

omit [DecidableEq X] in
theorem rate_lt : rate X < 1 := by simp [rate]; positivity

structure Level (K₀ : Set (Finset X)) (n : ℕ) where
  V : Type u
  [fin : Fintype V]
  cells : Set (Finset V)
  chart : Grid K₀ cells (Fintype.card X + 1) (rate X ^ n)

attribute [instance] Level.fin

def levels (K₀ : Set (Finset X)) : (n : ℕ) → Level K₀ n
  | 0 => { V := X, cells := K₀, chart := by simpa using initial K₀ }
  | n + 1 => by
    let T := levels K₀ n
    letI : DecidableEq T.V := Classical.decEq _
    exact { V := Faces T.cells, cells := sdK T.cells,
            chart := by simpa only [pow_succ', rate] using advance T.chart (pow_nonneg rate_nonneg n) }

theorem next_populated (n : ℕ) (a : (levels K₀ (n + 1)).V) :
    ∃ t ∈ (levels K₀ (n + 1)).cells, a ∈ t :=
  ⟨{a}, sd_single a, Finset.mem_singleton_self _⟩

omit [Fintype X] [DecidableEq X] in
theorem cell_vertex_bound (G : Grid K₀ K N D) (z : Realize K) (a : A)
    {t : Finset A} (ht : t ∈ K) (hsub : z.val.weights.support ⊆ t) (ha : a ∈ t) (j : X) :
    |(G.e z).val.weights j - G.pt a j| ≤ D := by
  have hh (i : A) : |z.val.weights i * (G.pt i j - G.pt a j)| ≤ z.val.weights i * D := by
    rw [abs_mul, abs_of_nonneg (z.val.nonneg _)]
    by_cases hi : i ∈ z.val.weights.support
    · exact mul_le_mul_of_nonneg_left (G.gap t ht _ (hsub hi) _ ha j) (z.val.nonneg i)
    · rw [Finsupp.notMem_support_iff.mp hi]; simp
  rw [G.coord]
  have H := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => hh i))
  simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype] using H

omit [Fintype X] [DecidableEq X] in
theorem support_bound (G : Grid K₀ K N D) (z : Realize K) (a : A)
    (ha : a ∈ z.val.weights.support) (j : X) : |(G.e z).val.weights j - G.pt a j| ≤ D := by
  obtain ⟨t, ht, hsub⟩ := z.property
  exact cell_vertex_bound G z a ht hsub (hsub ha) j

omit [Fintype X] [DecidableEq X] in
theorem cell_pair_bound (G : Grid K₀ K N D) (z w : Realize K) {t : Finset A} (ht : t ∈ K)
    (hz : z.val.weights.support ⊆ t) (hw : w.val.weights.support ⊆ t) (j : X) :
    |(G.e z).val.weights j - (G.e w).val.weights j| ≤ D := by
  have hh (i : A) : |z.val.weights i * (G.pt i j - (G.e w).val.weights j)| ≤ z.val.weights i * D := by
    rw [abs_mul, abs_of_nonneg (z.val.nonneg _)]
    by_cases hi : i ∈ z.val.weights.support
    · rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (cell_vertex_bound G w i ht hw (hz hi) j) (z.val.nonneg i)
    · rw [Finsupp.notMem_support_iff.mp hi]; simp
  rw [G.coord z]
  have H := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => hh i))
  simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype] using H

abbrev metric (K₀ : Set (Finset X)) : MetricSpace (Realize K₀) :=
  ((StdSimplex.isEmbedding_toFun_comp_weights ℝ X).comp Topology.IsEmbedding.subtypeVal).comapMetricSpace
    (fun x : Realize K₀ => (x.val.weights : X → ℝ))

omit [Fintype X] [DecidableEq X] in
theorem vertex_coord (G : Grid K₀ K N D) (hv : ∀ v : A, ∃ s ∈ K, v ∈ s) (a : A) (j : X) :
    (G.e (vertex K hv a)).val.weights j = G.pt a j := by
  rw [G.coord]
  classical
  simp [vertex, Finsupp.single_apply, ite_mul]

omit [DecidableEq X] in
theorem chart_star (G : Grid K₀ K N D) (hv : ∀ v : A, ∃ s ∈ K, v ∈ s) (hD : 0 ≤ D)
    (z : Realize K) (a : A) (ha : a ∈ z.val.weights.support) :
    let _ := metric K₀; dist (G.e z) (G.e (vertex K hv a)) ≤ D := by
  let _ := metric K₀
  change dist ((G.e z).val.weights : X → ℝ) ((G.e (vertex K hv a)).val.weights : X → ℝ) ≤ D
  refine (dist_pi_le_iff hD).mpr (fun j => ?_)
  change |(G.e z).val.weights j - (G.e (vertex K hv a)).val.weights j| ≤ D
  rw [vertex_coord]
  exact support_bound G _ _ ha _

omit [DecidableEq X] in
theorem diameter (G : Grid K₀ K N D) (hD : 0 ≤ D) (t : Finset A) (ht : t ∈ K) :
    letI := metric K₀; Metric.diam (geometricFace K G.e t) ≤ D := by
  let _ := metric K₀
  apply Metric.diam_le_of_forall_dist_le hD
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  change dist ((G.e z).val.weights : X → ℝ) ((G.e w).val.weights : X → ℝ) ≤ D
  exact (dist_pi_le_iff hD).mpr (fun j => cell_pair_bound G z w ht hz hw j)

variable {W : Type v} [Fintype W] [DecidableEq W] {L : Set (Finset W)}

/-- Finite simplicial approximation on an explicit iterated barycentric subdivision. -/
theorem finite_approximation (f : C(Realize K₀, Realize L)) :
    ∃ n : ℕ, let T := levels K₀ (n + 1)
             ∃ g : T.V → W, ∃ hg : SimpMap (K := T.cells) (L := L) g,
               (f.comp (T.chart.e : C(_, _))).Homotopic
                 ⟨onOriginal g hg, original_cont g hg⟩ := by
  let _ : MetricSpace (Realize K₀) := metric K₀
  let _ : (CategoryTheory.nerve (Faces K₀)).Finite := FinitePosetAttachment.nerveFin
  let _ : CompactSpace (SSet.toTop.obj (CategoryTheory.nerve (Faces K₀))) :=
    compactSpace_realization _
  let _ : CompactSpace (Realize K₀) :=
    Layers.nerveBaryHomeo.surjective.compactSpace Layers.nerveBaryHomeo.continuous
  obtain ⟨δ, hδ, go⟩ := StarRealization.approximation.{u, _, _} f
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (rate_lt (X := X))
  let T := levels K₀ (n + 1)
  let G := T.chart
  have hv : ∀ a : T.V, ∃ t ∈ T.cells, a ∈ t := next_populated n
  have small : rate X ^ (n + 1) < δ :=
    (show rate X ^ (n + 1) ≤ rate X ^ n by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg rate_nonneg n) rate_lt.le).trans_lt hn
  obtain ⟨g, hg, hfaces, ⟨H⟩⟩ := go T.V T.cells G.e (fun a => G.e (vertex T.cells hv a)) (by
    intro x a ha
    have he := chart_star G hv (pow_nonneg rate_nonneg _) (G.e.symm x) a ha
    rw [G.e.apply_symm_apply] at he
    exact he.trans_lt small)
  refine ⟨n, g, hfaces, ?_⟩
  have heq : (approx f (coords G.e) g hg).comp (G.e : C(_, _)) =
      (⟨onOriginal g hfaces, original_cont g hfaces⟩ : C(Realize T.cells, Realize L)) := by
    ext z : 1
    apply Subtype.ext
    change ((G.e.symm (G.e z)).val.map g) = z.val.map g
    rw [G.e.symm_apply_apply]
  rw [← heq]
  exact ⟨H.compContinuousMap _⟩

variable {B : Type u} [Fintype B] [DecidableEq B] {K₁ : Set (Finset B)}

/-- Finite nerve simplicial approximation: every continuous map between finite simplicial
carriers is homotopic (up to explicit subdivision homeomorphisms) to the realization of
an order-preserving map between finite face posets. -/
theorem finite_nerve_approximation (f : C(Realize K₀, Realize K₁)) :
    ∃ n : ℕ, let T := levels K₀ (n + 1)
             ∃ g : T.V → B, ∃ hg : SimpMap (K := T.cells) (L := K₁) g,
               (f.comp ((Layers.nerveBaryHomeo.trans T.chart.e) : C(_, _))).Homotopic
                 ((Layers.nerveBaryHomeo (K := K₁) : C(_, _)).comp
                    (toTop.map (nerveMap (imageFace g hg).monotone.functor)).hom) := by
  obtain ⟨n, g, hg, ⟨H⟩⟩ := finite_approximation f
  refine ⟨n, g, hg, ⟨?_⟩⟩
  exact (H.compContinuousMap (baryN (K := (levels K₀ (n + 1)).cells))).trans
    (realizedComparison g hg)

end
end Mesh

end FiniteSimplicialApproximation
end HigherToposTheory
