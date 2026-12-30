module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheafified chart-label coproducts and local boundary matching

This module develops the sheafified simplicial matching ingredient of
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704)
(IAS April 2017, printed p. 686), keeping derived compact-support coefficients and the full
counterexample separate.

Given a simplicial set `S` of chart labels over a topological space `X` whose charts `C.dom d a`
are open and respected by all simplicial operators:

* `HCFMatching.raw C U` is the simplicial subcomplex of constant chart labels supported on `U`.
* `HCFMatching.loc C U` is the simplicial set of locally constant supported sections on `U`.
  Each level `HCFMatching.level C d` satisfies unique gluing on open covers
  (`HCFMatching.level_sheaf`), identifies with continuous sections of the étalé space
  `HCFMatching.Etale C d` (`HCFMatching.etaleEquiv`), and is the categorical coproduct of the
  representable sheaves on the chart opens in the cover-sheaf category `HCFMatching.Sh X`
  (`HCFMatching.sheafIsColimit`).
* `HCFMatching.locally_raw` shows that every map from a finite simplicial set `K` into `loc C U`
  locally factors through `includeRaw C W` by intersecting neighborhoods of the finitely many
  nondegenerate simplices of `K`.
* `HCFMatching.matching_iff` transfers boundary lifting between `raw` and `loc` in every degree.
* For any open basis `D : I → Set X`, `HCFMatching.atlas` constructs the antitone chart-label
  simplicial set `HCFMatching.labelSet D`, `HCFMatching.atlas_raw_matching` supplies raw boundary
  fillers, and `HCFMatching.basis_matching` / `HCFMatching.site_boundary` yield local boundary
  fillers for the sheafified simplicial presheaf `HCFMatching.locOn`.
* Finally, `HCFMatching.shEquivTopCatSheaf` establishes an equivalence between `HCFMatching.Sh X`
  and Mathlib's bundled site-sheaf category `TopCat.Sheaf (Type u) (TopCat.of X)`, and
  `HCFMatching.topCatSheafIsColimit` identifies each degree `HCFMatching.topCatSheafLevel C d` as
  the categorical coproduct of the representable sheaves `HCFMatching.topCatReprOpen` there.
-/

@[expose] public section

universe u

namespace HigherToposTheory

namespace HCFMatching

open CategoryTheory SSet Opposite TopologicalSpace
open scoped Simplicial

section Sections

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}}

/-- Simplicial chart-label data on a topological space `X`: each `d`-simplex `a` of `S` carries an
open chart `dom d a ⊆ X`, and every simplicial operator enlarges support. -/
structure Charts (S : SSet.{u}) (X : Type u) [TopologicalSpace X] where
  dom : (d : SimplexCategoryᵒᵖ) → S.obj d → Set X
  open_dom : ∀ d a, IsOpen (dom d a)
  map_dom : ∀ {d e} (f : d ⟶ e) (a : S.obj d), dom d a ≤ dom e (S.map f a)

variable (C : Charts S X)

/-- The subcomplex of `S` consisting of raw (constant) labels whose chart contains `U`. -/
def raw (U : Set X) : S.Subcomplex where
  obj d := {a | U ≤ C.dom d a}
  map f _ ha := ha.trans (C.map_dom f _)

/-- A locally constant section of degree `d` over `U` supported in its chart opens. -/
structure Sec (U : Set X) (d : SimplexCategoryᵒᵖ) where
  val : U → S.obj d
  support : ∀ x : U, x.val ∈ C.dom d (val x)
  locally : ∀ x : U, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ ∀ y : U, y.val ∈ V → val y = val x

@[ext]
theorem sec_ext {U d} {a b : Sec C U d} (h : ∀ x, a.val x = b.val x) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- Simplicial action on locally constant supported sections. -/
def secMap {U : Set X} {d e} (f : d ⟶ e) (s : Sec C U d) : Sec C U e where
  val x := S.map f (s.val x)
  support x := C.map_dom f (s.val x) (s.support x)
  locally x := by
    obtain ⟨V, vo, hV, h⟩ := s.locally x
    exact ⟨V, vo, hV, fun y hy => congrArg (S.map f) (h y hy)⟩

/-- The simplicial set of locally constant supported sections over `U`. -/
def loc (U : Set X) : SSet.{u} where
  obj d := Sec C U d
  map f := ↾(secMap C f)
  map_id d := by ext s x; exact ConcreteCategory.congr_hom (S.map_id d) (s.val x)
  map_comp f g := by ext s x; exact ConcreteCategory.congr_hom (S.map_comp f g) (s.val x)

/-- Restriction of locally constant supported sections along an inclusion `V ≤ U`. -/
def res {U V : Set X} (h : V ≤ U) : loc C U ⟶ loc C V where
  app _ := ↾(fun s => {
    val := fun x => s.val ⟨x.val, h x.property⟩
    support := fun x => s.support ⟨x.val, h x.property⟩
    locally := fun x => by
      obtain ⟨W, wo, hw, eq⟩ := s.locally ⟨x.val, h x.property⟩
      exact ⟨W, wo, hw, fun y hy => eq ⟨y.val, h y.property⟩ hy⟩ })
  naturality _ _ _ := rfl

/-- Evaluation of locally constant sections at a point `x ∈ U`. -/
def ev {U : Set X} (x : U) : loc C U ⟶ S where
  app _ := ↾(fun s => s.val x)
  naturality _ _ _ := rfl

/-- Inclusion of constant raw sections on `U` into locally constant supported sections on `U`. -/
def includeRaw (U : Set X) : (raw C U : SSet) ⟶ loc C U where
  app _ := ↾(fun s => {
    val := fun _ => s.val
    support := fun y => s.property y.property
    locally := fun _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩ })
  naturality _ _ _ := rfl

end Sections

section FiniteDescent

open CategoryTheory SSet Opposite
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S K : SSet.{u}} (C : Charts S X)

/-- Two simplicial maps out of `K` agree once they agree on all nondegenerate simplices of `K`. -/
theorem by_nondegenerate (g h : K ⟶ S) (H : ∀ a : K.N, g.app _ a.simplex = h.app _ a.simplex) :
    g = h := by
  ext d z
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ n =>
  obtain ⟨m, f, _, t, rfl⟩ := K.exists_nonDegenerate z
  have h1 := ConcreteCategory.congr_hom (g.naturality f.op) t.val
  have h2 := ConcreteCategory.congr_hom (h.naturality f.op) t.val
  exact h1.trans ((congrArg (S.map f.op) (H (SSet.N.mk t.val t.property))).trans h2.symm)

/-- A map from a finite simplicial set `K` into `loc C U` is simultaneously constant on an open
neighborhood of any point `x ∈ U`, obtained from its finitely many nondegenerate simplices. -/
theorem simultaneous [K.Finite] {U : Set X} (u : IsOpen U) (g : K ⟶ loc C U) (x : U) :
    ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧
      ∀ y : U, y.val ∈ W → g ≫ ev C y = g ≫ ev C x := by
  choose N hN hx he using fun a : K.N => (g.app _ a.simplex).locally x
  let W := U ∩ ⋂ a, N a
  refine ⟨W, u.inter (isOpen_iInter_of_finite hN), ⟨x.property, Set.mem_iInter.mpr hx⟩,
    Set.inter_subset_left, ?_⟩
  intro y hy
  apply by_nondegenerate
  intro a; exact he a y (Set.mem_iInter.mp hy.2 a)

/-- Every map from a finite simplicial set `K` into `loc C U` locally factors through a raw
simplicial map over an open neighborhood `W ⊆ U` of `x`. -/
theorem locally_raw [K.Finite] {U : Set X} (u : IsOpen U) (g : K ⟶ loc C U) (x : U) :
    ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧ ∃ h : W ⊆ U, ∃ a : K ⟶ (raw C W : SSet),
      a ≫ includeRaw C W = g ≫ res C h ∧ a ≫ (raw C W).ι = g ≫ ev C x := by
  obtain ⟨W, wo, hx, h, hw⟩ := simultaneous C u g x
  let p := g ≫ ev C x
  have hsub {d} (a : K.obj d) : W ⊆ C.dom d (p.app d a) := by
    intro z hz
    let y : U := ⟨z, h hz⟩
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (hw y hz) d) a
    exact h' ▸ (g.app d a).support y
  let b : K ⟶ (raw C W : SSet) := {
    app d := ↾(fun a => ⟨p.app d a, hsub a⟩)
    naturality := fun d e f => by
      apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext
      change p.app e (K.map f a) = S.map f (p.app d a)
      exact ConcreteCategory.congr_hom (p.naturality f) a }
  refine ⟨W, wo, hx, h, b, ?_, ?_⟩
  · ext d a
    apply sec_ext C; intro y
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hw ⟨y.val, h y.property⟩ y.property) d) a).symm
  · rfl

end FiniteDescent

section Transfer

open CategoryTheory SSet Opposite
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S K L : SSet.{u}} (C : Charts S X)

/-- Restriction of raw constant sections along `W ⊆ U`. -/
def rawRes {U W : Set X} (h : W ⊆ U) : (raw C U : SSet) ⟶ (raw C W : SSet) where
  app _ := ↾(fun a => ⟨a.val, h.trans a.property⟩)
  naturality _ _ _ := rfl

theorem unit_res {U W : Set X} (h : W ⊆ U) :
    rawRes C h ≫ includeRaw C W = includeRaw C U ≫ res C h := rfl

theorem res_res {U W V : Set X} (h : W ⊆ U) (k : V ⊆ W) :
    res C h ≫ res C k = res C (k.trans h) := rfl

/-- Local lifting along `i : K ⟶ L` into the raw presheaf of constant supported labels. -/
def RawLifts (i : K ⟶ L) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ (a : K ⟶ (raw C U : SSet)) (x : U),
    ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ ∃ h : V ⊆ U, ∃ b : L ⟶ (raw C V : SSet),
      i ≫ b = a ≫ rawRes C h

/-- Local lifting along `i : K ⟶ L` into the sheafified locally constant sections. -/
def LocalLifts (i : K ⟶ L) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ (a : K ⟶ loc C U) (x : U),
    ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ ∃ h : V ⊆ U, ∃ b : L ⟶ loc C V,
      i ≫ b = a ≫ res C h

/-- Local lifting along `i : K ⟶ L` transfers from `raw C` to `loc C` whenever `K` is finite. -/
theorem transfer [K.Finite] (i : K ⟶ L) (h : RawLifts C i) : LocalLifts C i := by
  intro U u a x
  obtain ⟨W, w, hx, hWU, c, hc, _⟩ := locally_raw C u a x
  obtain ⟨V, v, hv, hVW, b, hb⟩ := h W w c ⟨x.val, hx⟩
  refine ⟨V, v, hv, hVW.trans hWU, b ≫ includeRaw C V, ?_⟩
  calc
    i ≫ b ≫ includeRaw C V = (c ≫ rawRes C hVW) ≫ includeRaw C V := by rw [← Category.assoc, hb]
    _ = (c ≫ includeRaw C W) ≫ res C hVW := by rw [Category.assoc, unit_res, Category.assoc]
    _ = a ≫ res C (hVW.trans hWU) := by rw [hc, Category.assoc, res_res]

/-- Specialization of `transfer` to the simplicial boundary inclusions `∂Δ[n] ⟶ Δ[n]`. -/
theorem boundary (h : ∀ n : ℕ, RawLifts C (SSet.boundary.{u} n).ι) (n : ℕ) :
    LocalLifts C (SSet.boundary.{u} n).ι := transfer C _ (h n)

end Transfer

section Etale

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X)

/-- Unique gluing of locally constant supported sections on an open cover. -/
theorem glue_sections {d : SimplexCategoryᵒᵖ} {J : Type*} {U : Set X} (V : J → Set X)
    (vo : ∀ j, IsOpen (V j)) (sub : ∀ j, V j ⊆ U) (cover : U ⊆ ⋃ j, V j)
    (a : ∀ j, Sec C (V j) d)
    (h : ∀ i j z (p : z ∈ V i) (q : z ∈ V j), (a i).val ⟨z, p⟩ = (a j).val ⟨z, q⟩) :
    ∃! b : Sec C U d, ∀ j z (p : z ∈ V j), b.val ⟨z, sub j p⟩ = (a j).val ⟨z, p⟩ := by
  classical
  choose k hk using fun x : U => Set.mem_iUnion.mp (cover x.property)
  let v (x : U) := (a (k x)).val ⟨x.val, hk x⟩
  have hv (x : U) (j : J) (hj : x.val ∈ V j) : v x = (a j).val ⟨x.val, hj⟩ := h _ _ _ _ _
  let b : Sec C U d := {
    val := v
    support := fun x => (a (k x)).support ⟨x.val, hk x⟩
    locally := fun x => by
      obtain ⟨W, wo, hx, hw⟩ := (a (k x)).locally ⟨x.val, hk x⟩
      refine ⟨V (k x) ∩ W, (vo _).inter wo, ⟨hk x, hx⟩, fun y hy => ?_⟩
      exact (hv y (k x) hy.1).trans (hw ⟨y.val, hy.1⟩ hy.2) }
  refine ⟨b, fun j z p => hv _ j p, ?_⟩
  intro c hc; apply sec_ext C; intro x
  exact hc (k x) x.val (hk x)

/-- The étalé space (disjoint sum of chart opens) in simplicial degree `d`. -/
abbrev Etale (d : SimplexCategoryᵒᵖ) := Σ i : S.obj d, C.dom d i

/-- Projection from the degree-`d` étalé space to `X`. -/
def etaleProj (d : SimplexCategoryᵒᵖ) : C(Etale C d, X) :=
  ⟨fun t => t.2.val, continuous_sigma fun _ => continuous_subtype_val⟩

/-- Continuous sections of `etaleProj C d` over `U`. -/
def etaleSec (U : Set X) (d : SimplexCategoryᵒᵖ) :=
  {q : C(U, Etale C d) // ∀ x, etaleProj C d (q x) = x.val}

def point {U d} (s : Sec C U d) (x : U) : Etale C d := ⟨s.val x, ⟨x.val, s.support x⟩⟩

theorem continuous_point {U d} (s : Sec C U d) : Continuous (point C s) := by
  apply continuousOn_univ.mp
  apply continuousOn_of_locally_continuousOn
  intro x _
  obtain ⟨W, wo, hx, hw⟩ := s.locally x
  refine ⟨Subtype.val ⁻¹' W, wo.preimage continuous_subtype_val, hx, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let T := Set.univ ∩ ((Subtype.val : U → X) ⁻¹' W)
  have hm (z : T) : z.val.val ∈ C.dom d (s.val x) := (hw z.val z.property.2) ▸ s.support z.val
  let b (z : T) : C.dom d (s.val x) := ⟨z.val.val, hm z⟩
  have hb : Continuous b := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hh : Continuous (fun z : T => (⟨s.val x, b z⟩ : Etale C d)) :=
    (@continuous_sigmaMk (S.obj d) (fun j => ↥(C.dom d j)) _ (s.val x)).comp hb
  apply hh.congr
  intro z
  refine Sigma.ext (hw z.val z.property.2).symm ?_
  apply (Subtype.heq_iff_coe_eq (fun p => by
    change p ∈ C.dom d (s.val x) ↔ p ∈ C.dom d (s.val z.val)
    rw [hw z.val z.property.2])).mpr
  rfl

def ofEtale {U d} (q : etaleSec C U d) : Sec C U d where
  val x := (q.val x).1
  support x := (q.property x) ▸ (q.val x).2.property
  locally x := by
    let i := (q.val x).1
    let T := q.val ⁻¹' (Set.range (fun z : C.dom d i => (⟨i, z⟩ : Etale C d)))
    have hT : IsOpen T := isOpen_range_sigmaMk.preimage q.val.continuous
    obtain ⟨W, wo, hW⟩ := isOpen_induced_iff.mp hT
    have hx : x ∈ T := ⟨(q.val x).2, rfl⟩
    refine ⟨W, wo, show x ∈ (Subtype.val ⁻¹' W) from hW.symm ▸ hx, ?_⟩
    intro y hy
    obtain ⟨_, eq⟩ := (show y ∈ T from hW ▸ (show y ∈ (Subtype.val ⁻¹' W) from hy))
    exact (congrArg Sigma.fst eq).symm

/-- Equivalence between locally constant supported sections and continuous sections of `Etale`. -/
def etaleEquiv (U d) : Sec C U d ≃ etaleSec C U d where
  toFun s := ⟨⟨point C s, continuous_point C s⟩, fun _ => rfl⟩
  invFun := ofEtale C
  left_inv _ := rfl
  right_inv q := by
    apply Subtype.ext; apply ContinuousMap.ext; intro x
    change point C (ofEtale C q) x = q.val x
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq; apply Subtype.ext; exact (q.property x).symm

end Etale

section Controls

open CategoryTheory SSet Opposite Set
open scoped Simplicial

/-- Constant `Bool`-valued simplicial set used as a two-chart control. -/
def two : SSet.{0} := (Functor.const _).obj (Bool : Type)

/-- Two full-space charts on the discrete two-point space `Bool`. -/
def double : Charts two Bool where
  dom _ _ := Set.univ
  open_dom _ _ := isOpen_univ
  map_dom _ _ := le_rfl

/-- A nonconstant locally constant section on the disconnected space `Bool`. -/
def switching (d : SimplexCategoryᵒᵖ) : Sec double Set.univ d where
  val x := x.val
  support _ := Set.mem_univ _
  locally x := ⟨{x.val}, isOpen_discrete _, Set.mem_singleton _, fun _ hy => hy⟩

/-- On a disconnected open, `includeRaw` is not surjective: locally constant sections can vary
across connected components. -/
theorem disconnected (d : SimplexCategoryᵒᵖ) :
    ¬ Function.Surjective ((includeRaw double Set.univ).app d) := by
  rintro h
  obtain ⟨s, hs⟩ := h (switching d)
  have h0 := congrArg (fun z : Sec double Set.univ d => z.val ⟨false, Set.mem_univ _⟩) hs
  have h1 := congrArg (fun z : Sec double Set.univ d => z.val ⟨true, Set.mem_univ _⟩) hs
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- Over the empty open, there is a unique locally constant supported section in every degree. -/
@[instance_reducible]
def empty_sections {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X) (d) :
    Unique (Sec C ∅ d) := {
      default := { val := fun x => x.property.elim, support := fun x => x.property.elim,
                   locally := fun x => x.property.elim }
      uniq := fun _ => sec_ext C (fun x => x.property.elim) }

end Controls

section Reflection

open CategoryTheory SSet Opposite
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S K L : SSet.{u}} (C : Charts S X)

/-- Local lifting along `i : K ⟶ L` reflects from `loc C` back to `raw C` whenever `L` is finite. -/
theorem reflect_lifts [L.Finite] (i : K ⟶ L) (h : LocalLifts C i) : RawLifts C i := by
  intro U u a x
  obtain ⟨W, w, hx, hWU, c, hc⟩ := h U u (a ≫ includeRaw C U) x
  obtain ⟨V, v, hv, hVW, b, _, hb⟩ := locally_raw C w c ⟨x.val, hx⟩
  refine ⟨V, v, hv, hVW.trans hWU, b, ?_⟩
  apply (cancel_mono (raw C V).ι).1
  rw [Category.assoc, hb, ← Category.assoc, hc]
  rfl

/-- Boundary lifting before and after sheafification are equivalent in every simplicial degree. -/
theorem matching_iff (n : ℕ) :
    RawLifts C (SSet.boundary.{u} n).ι ↔ LocalLifts C (SSet.boundary.{u} n).ι :=
  ⟨transfer C _, reflect_lifts C _⟩

end Reflection

section EtaleCoproduct

open CategoryTheory SSet Opposite Set

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X)

def fiberInc {d} (i : S.obj d) : C(C.dom d i, Etale C d) :=
  ⟨fun x => ⟨i, x⟩, @continuous_sigmaMk (S.obj d) (fun j => ↥(C.dom d j)) _ i⟩

def fiberProj {d} (i : S.obj d) : C(C.dom d i, X) := ⟨Subtype.val, continuous_subtype_val⟩

def overMaps {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, X)) (q : C(B, X)) :=
  {f : C(A, B) // ∀ a, q (f a) = p a}

/-- Universal property of `Etale C d` as the coproduct of chart opens over `X`. -/
def coproductOver (d) {Y : Type*} [TopologicalSpace Y] (p : C(Y, X)) :
    overMaps (etaleProj C d) p ≃ ∀ i : S.obj d, overMaps (fiberProj C (d := d) i) p where
  toFun f i := ⟨f.val.comp (fiberInc C i), fun x => f.property ⟨i, x⟩⟩
  invFun f := ⟨⟨fun x => (f x.1).val x.2, continuous_sigma fun i => (f i).val.continuous⟩,
    fun x => (f x.1).property x.2⟩
  left_inv _ := by apply Subtype.ext; ext; rfl
  right_inv _ := by funext _; apply Subtype.ext; ext; rfl

def etaleMap {d e} (f : d ⟶ e) : C(Etale C d, Etale C e) := {
  toFun := fun z => ⟨S.map f z.1, ⟨z.2.val, C.map_dom f z.1 z.2.property⟩⟩
  continuous_toFun := continuous_sigma fun i =>
    (fiberInc C (d := e) (S.map f i)).continuous.comp
      (continuous_subtype_val.subtype_mk (fun x : C.dom d i => C.map_dom f i x.property)) }

theorem over_f (d e) (f : d ⟶ e) (x : Etale C d) :
    etaleProj C e (etaleMap C f x) = etaleProj C d x := rfl

theorem sections_map {d e} (f : d ⟶ e) (U) (s : Sec C U d) :
    (etaleEquiv C U e (secMap C f s)).val = (etaleMap C f).comp (etaleEquiv C U d s).val := rfl

theorem sections_res {U V : Set X} (h : V ⊆ U) (d) (s : Sec C U d) (x : V) :
    (etaleEquiv C V d ((res C h).app d s)).val x =
      (etaleEquiv C U d s).val ⟨x.val, h x.property⟩ := rfl

end EtaleCoproduct

section Atlas

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X I : Type u} [TopologicalSpace X] (D : I → Set X)

/-- Nonempty subsets of the vertices of `d`, indexing faces of `Δ[d]`. -/
abbrev Face (d : SimplexCategoryᵒᵖ) := {s : Finset (Fin (d.unop.len + 1)) // s.Nonempty}

def allFace (d : SimplexCategoryᵒᵖ) : Face d := ⟨Finset.univ, Finset.univ_nonempty⟩

def img {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) (s : Face e) : Face d :=
  ⟨s.val.image f.unop.toOrderHom, s.property.image _⟩

theorem img_id (d) (s : Face d) : img (𝟙 d) s = s := by
  apply Subtype.ext
  change s.val.image id = s.val
  exact Finset.image_id

theorem img_comp {d e k} (f : d ⟶ e) (g : e ⟶ k) (s : Face k) :
    img (f ≫ g) s = img f (img g s) := by
  apply Subtype.ext
  change _ = Finset.image _ (Finset.image _ _)
  rw [Finset.image_image]
  rfl

/-- An antitone assignment of chart indices to nonempty faces of a simplex. -/
structure AntitoneLabel (d : SimplexCategoryᵒᵖ) where
  value : Face d → I
  reverses : ∀ s t, s.val ⊆ t.val → D (value t) ⊆ D (value s)

omit [TopologicalSpace X] in
@[ext]
theorem label_ext {d} {a b : AntitoneLabel D d} (h : ∀ z, a.value z = b.value z) : a = b := by
  cases a; cases b; congr 1; exact funext h

def preLabel {d e} (f : d ⟶ e) (a : AntitoneLabel D d) : AntitoneLabel D e where
  value s := a.value (img f s)
  reverses s t h := a.reverses (img f s) (img f t) (Finset.image_subset_image h)

/-- The simplicial set of antitone chart-index labellings of simplices. -/
def labelSet : SSet.{u} where
  obj d := AntitoneLabel D d
  map f := ↾(preLabel D f)
  map_id d := by ext a s; exact congrArg a.value (img_id _ _)
  map_comp f g := by ext a s; exact congrArg a.value (img_comp _ _ _)

/-- The chart assignment on `labelSet D` given by the top-face chart open. -/
def atlas (o : ∀ j, IsOpen (D j)) : Charts (labelSet D) X where
  dom d a := D (a.value (allFace d))
  open_dom _ _ := o _
  map_dom f a := a.reverses (img f (allFace _)) (allFace _) (Finset.subset_univ _)

theorem atlas_rule (o : ∀ j, IsOpen (D j)) {d e} (f : d ⟶ e) (a : AntitoneLabel D d) :
    (atlas D o).dom e ((labelSet D).map f a) = D (a.value (img f (allFace e))) := rfl

theorem atlas_raw (o : ∀ j, IsOpen (D j)) (U : Set X) (d) (a : AntitoneLabel D d) :
    a ∈ (raw (atlas D o) U).obj d ↔ U ⊆ D (a.value (allFace d)) := Iff.rfl

end Atlas

section FaceFactorization

open CategoryTheory SSet Opposite Set
open scoped Simplicial

abbrev Faces (n : ℕ) := Face (op ⦋n⦌)

def arity {n} (s : Faces n) := s.val.card - 1

theorem arity_correct {n} (s : Faces n) : s.val.card = arity s + 1 := by
  have := Finset.card_pos.mpr s.property
  unfold arity
  omega

def ord {n} (s : Faces n) := s.val.orderIsoOfFin (arity_correct s)

def faceι {n} (s : Faces n) : ⦋arity s⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom (s.val.orderEmbOfFin (arity_correct s)).toOrderHom

theorem faceι_img {n} (s : Faces n) : img (faceι s).op (allFace _) = s := by
  apply Subtype.ext
  exact s.val.image_orderEmbOfFin_univ (arity_correct s)

def fullImage {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Faces n := img f.op (allFace _)

theorem image_mem {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i) : f.toOrderHom i ∈ (fullImage f).val :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def factorFace {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Faces n)
    (h : ∀ i, f.toOrderHom i ∈ s.val) : ⦋m⦌ ⟶ ⦋arity s⦌ :=
  SimplexCategory.mkHom {
    toFun := fun i => (ord s).symm ⟨f.toOrderHom i, h i⟩
    monotone' := fun _ _ h => (ord s).symm.monotone (f.toOrderHom.monotone h) }

theorem factor_comm {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Faces n) (h) :
    factorFace f s h ≫ faceι s = f := by
  ext i : 3
  exact congrArg Subtype.val ((ord s).apply_symm_apply ⟨_, h i⟩)

theorem factor_onto {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Function.Surjective (factorFace f (fullImage f) (image_mem f)).toOrderHom := by
  intro j
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((ord (fullImage f) j).property)
  use i
  apply (ord (fullImage f)).injective
  change (ord _) ((ord _).symm _) = _
  rw [OrderIso.apply_symm_apply]
  exact Subtype.ext hi

theorem full_iff {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    fullImage f = allFace _ ↔ Function.Surjective f.toOrderHom := by
  constructor
  · intro h y
    have mem : y ∈ (fullImage f).val := by rw [h]; exact Finset.mem_univ _
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp mem
    exact ⟨x, hx⟩
  · intro h
    apply Subtype.ext
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := h y
    exact image_mem _ x

theorem whole_comp {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : Faces m) :
    fullImage (faceι t ≫ f) = img f.op t := by
  change img (f.op ≫ (faceι t).op) (allFace _) = _
  rw [img_comp, faceι_img]

def boundEl {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (h : ¬ Function.Surjective f.toOrderHom) :
    (∂Δ[n] : SSet.{u}) _⦋m⦌ := ⟨stdSimplex.objEquiv.symm f, h⟩

theorem face_proper {n} (s : Faces n) (h : s ≠ allFace _) :
    ¬ Function.Surjective (faceι s).toOrderHom := by
  intro e
  exact h ((faceι_img s).symm.trans ((full_iff _).mpr e))

end FaceFactorization

section BoundaryReading

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X I : Type u} {D : I → Set X} {n : ℕ}

abbrev BLabels (D : I → Set X) (n : ℕ) := (∂Δ[n] : SSet.{u}) ⟶ labelSet D

def readLabel (a : BLabels D n) {m} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom) :
    AntitoneLabel D (op ⦋m⦌) := a.app _ (boundEl f hf)

def lowerLabel (a : BLabels D n) (s : Faces n) (h : s ≠ allFace _) : I :=
  (readLabel a (faceι s) (face_proper s h)).value (allFace _)

theorem read_comp (a : BLabels D n) {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf)
    (g : ⦋k⦌ ⟶ ⦋m⦌) (hgf : ¬ Function.Surjective (g ≫ f).toOrderHom) (t : Faces k) :
    (readLabel a (g ≫ f) hgf).value t = (readLabel a f hf).value (img g.op t) := by
  exact congrArg (fun z : AntitoneLabel D _ => z.value t)
    (ConcreteCategory.congr_hom (a.naturality g.op) (boundEl f hf))

theorem image_proper {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom)
    (s : Faces m) : img f.op s ≠ allFace _ := by
  intro e
  apply hf
  intro j
  have hj : j ∈ (img f.op s).val := by rw [e]; exact Finset.mem_univ _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
  exact ⟨i, hi⟩

theorem read_top (a : BLabels D n) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf) :
    (readLabel a f hf).value (allFace _) = lowerLabel a (fullImage f) (image_proper f hf _) := by
  let s := fullImage f
  let q := factorFace f s (image_mem f)
  have e : q ≫ faceι s = f := factor_comm _ _ _
  have hn : ¬ Function.Surjective (q ≫ faceι s).toOrderHom := by rw [e]; exact hf
  have v := read_comp a (faceι s) (face_proper s (image_proper f hf _)) q hn (allFace _)
  have hq : img q.op (allFace _) = allFace _ := (full_iff q).mpr (factor_onto f)
  rw [hq] at v
  simpa only [e, lowerLabel, s] using v

theorem read_face (a : BLabels D n) {m} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf) (t : Faces m) :
    (readLabel a f hf).value t = lowerLabel a (img f.op t) (image_proper f hf t) := by
  have hn : ¬ Function.Surjective (faceι t ≫ f).toOrderHom :=
    fun e => hf (Function.Surjective.of_comp e)
  have v := read_comp a f hf (faceι t) hn (allFace _)
  rw [faceι_img] at v
  exact v.symm.trans (by simpa only [whole_comp] using read_top a (faceι t ≫ f) hn)

end BoundaryReading

section AtlasFillers

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X I : Type u} {D : I → Set X} {n : ℕ}

theorem lower_reverse (a : BLabels D n) (s t : Faces n) (hs : s ≠ allFace _) (ht : t ≠ allFace _)
    (h : s.val ⊆ t.val) : D (lowerLabel a t ht) ⊆ D (lowerLabel a s hs) := by
  have h0 (i) : (faceι s).toOrderHom i ∈ t.val :=
    h (s.val.orderEmbOfFin_mem (arity_correct s) i)
  let q := factorFace (faceι s) t h0
  have e : q ≫ faceι t = faceι s := factor_comm _ _ _
  have im : img (faceι t).op (fullImage q) = s := by
    change img (faceι t).op (img q.op (allFace _)) = _
    rw [← img_comp]
    change fullImage (q ≫ faceι t) = _
    rw [e]; exact faceι_img s
  have v := read_face a (faceι t) (face_proper t ht) (fullImage q)
  simp only [im] at v
  rw [← v]
  exact (readLabel a (faceι t) (face_proper t ht)).reverses _ _ (Finset.subset_univ _)

noncomputable def extendValues (a : BLabels D n) (j : I) (s : Faces n) : I :=
  if h : s = allFace _ then j else lowerLabel a s h

theorem extend_top (a : BLabels D n) (j : I) : extendValues a j (allFace _) = j := by
  simp [extendValues]

theorem extend_proper (a : BLabels D n) (j : I) (s : Faces n) (hs : s ≠ allFace _) :
    extendValues a j s = lowerLabel a s hs := by
  simp [extendValues, hs]

noncomputable def extendLabel (a : BLabels D n) (j : I)
    (hj : ∀ s (hs : s ≠ allFace _), D j ⊆ D (lowerLabel a s hs)) :
    AntitoneLabel D (op ⦋n⦌) where
  value := extendValues a j
  reverses s t h := by
    by_cases hs : s = allFace _
    · have ht : t = allFace _ := by
        subst s
        apply Subtype.ext
        exact Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x))
      rw [hs, ht]
    · rw [extend_proper _ _ _ hs]
      by_cases ht : t = allFace _
      · rw [ht, extend_top]
        exact hj s hs
      · rw [extend_proper _ _ _ ht]
        exact lower_reverse a s t hs ht h

theorem boundary_value (a : BLabels D n) (j : I) (hj) {m} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf)
    (s : Faces m) : (extendLabel a j hj).value (img f.op s) = (readLabel a f hf).value s := by
  change extendValues a j _ = _
  rw [extend_proper _ _ _ (image_proper _ hf _), read_face]

variable [TopologicalSpace X] (o : ∀ j, IsOpen (D j))

abbrev forgetRaw {U : Set X} (a : (∂Δ[n] : SSet.{u}) ⟶ (raw (atlas D o) U : SSet)) :
    BLabels D n :=
  a ≫ (raw (atlas D o) U).ι

theorem lower_support {U : Set X} (a : (∂Δ[n] : SSet.{u}) ⟶ (raw (atlas D o) U : SSet))
    (s : Faces n) (hs : s ≠ allFace _) : U ⊆ D (lowerLabel (forgetRaw o a) s hs) :=
  (a.app _ (boundEl (faceι s) (face_proper s hs))).property

/-- Raw `n`-simplex filler of a boundary `a` over a basis chart `D j ⊆ U`. -/
noncomputable def fill {U : Set X} (a : (∂Δ[n] : SSet.{u}) ⟶ (raw (atlas D o) U : SSet))
    (j : I) (h : D j ⊆ U) : (Δ[n] : SSet.{u}) ⟶ (raw (atlas D o) (D j) : SSet) :=
  yonedaEquiv.symm (⟨extendLabel (forgetRaw o a) j (fun s hs => h.trans (lower_support o a s hs)),
    by
      change D j ⊆ D (extendValues _ _ _)
      rw [extend_top]⟩ : (raw (atlas D o) (D j) : SSet) _⦋n⦌)

theorem fill_comm {U : Set X} (a : (∂Δ[n] : SSet.{u}) ⟶ (raw (atlas D o) U : SSet))
    (j : I) (h : D j ⊆ U) :
    (SSet.boundary.{u} n).ι ≫ fill o a j h = a ≫ rawRes (atlas D o) h := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro b
  rcases d with ⟨⟨m⟩⟩
  apply Subtype.ext
  apply label_ext
  intro s
  exact boundary_value (forgetRaw o a) j (fun t ht => h.trans (lower_support o a t ht))
    (stdSimplex.objEquiv b.val) b.property s

/-- Every basis of open charts supplies raw boundary fillers in all degrees. -/
theorem atlas_raw_matching (basis : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ j : I, x ∈ D j ∧ D j ⊆ U)
    (n : ℕ) : RawLifts (atlas D o) (SSet.boundary.{u} n).ι := by
  intro U u a x
  obtain ⟨j, hx, h⟩ := basis U u x.val x.property
  exact ⟨D j, o j, hx, h, fill o a j h, fill_comm o a j h⟩

/-- Every basis of open charts supplies local boundary fillers after sheafification. -/
theorem atlas_sheaf_matching
    (basis : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ j : I, x ∈ D j ∧ D j ⊆ U)
    (n : ℕ) : LocalLifts (atlas D o) (SSet.boundary.{u} n).ι :=
  HCFMatching.boundary _ (atlas_raw_matching o basis) n

end AtlasFillers

section SiteBoundary

open CategoryTheory SSet Opposite Set TopologicalSpace
open scoped Simplicial

variable {X I : Type u} [TopologicalSpace X] (D : I → Set X)

theorem chart_open (basis : IsTopologicalBasis (range D)) (j : I) : IsOpen (D j) :=
  basis.isOpen ⟨j, rfl⟩

theorem basis_select (basis : IsTopologicalBasis (range D)) (U : Set X) (o : IsOpen U)
    (x : X) (hx : x ∈ U) : ∃ j : I, x ∈ D j ∧ D j ⊆ U := by
  obtain ⟨_, ⟨j, rfl⟩, xa, h⟩ := basis.exists_subset_of_mem_open hx o
  exact ⟨j, xa, h⟩

/-- Local boundary matching for the sheafified chart-label presheaf of a topological basis. -/
theorem basis_matching (basis : IsTopologicalBasis (range D)) (n : ℕ) :
    LocalLifts (atlas D (chart_open D basis)) (SSet.boundary.{u} n).ι :=
  atlas_sheaf_matching _ (basis_select D basis) n

/-- The poset of open subsets of `X` used for the explicit cover-sheaf model. -/
abbrev SiteOpen (X : Type u) [TopologicalSpace X] := {U : Set X // IsOpen U}

/-- The simplicial presheaf of locally constant supported sections on `SiteOpen X`. -/
def locOn {S : SSet.{u}} (C : Charts S X) : (SiteOpen X)ᵒᵖ ⥤ SSet.{u} where
  obj U := loc C U.unop.val
  map f := res C (leOfHom f.unop : _ ≤ _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Local boundary fillers on the poset `SiteOpen X`. -/
theorem site_boundary (basis : IsTopologicalBasis (range D)) (U V : SiteOpen X) (_ : V ≤ U)
    (k : ℕ) (a : (∂Δ[k] : SSet.{u}) ⟶ (locOn (atlas D (chart_open D basis))).obj (op V))
    (x : X) (hx : x ∈ V.val) :
    ∃ (W : SiteOpen X) (h : W ≤ V), x ∈ W.val ∧
      ∃ b : (Δ[k] : SSet.{u}) ⟶ (locOn (atlas D (chart_open D basis))).obj (op W),
        (SSet.boundary k).ι ≫ b =
          a ≫ (locOn (atlas D (chart_open D basis))).map (homOfLE h).op := by
  obtain ⟨W, w, hx', h, b, e⟩ := basis_matching D basis k V.val V.property a ⟨x, hx⟩
  exact ⟨⟨W, w⟩, h, hx', b, e⟩

end SiteBoundary

section CoverSheaves

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}}

/-- Type-valued presheaves on `SiteOpen X`. -/
abbrev Pre (X : Type u) [TopologicalSpace X] := (SiteOpen X)ᵒᵖ ⥤ Type u

/-- Restriction of a section of `A : Pre X` along `V ≤ U`. -/
abbrev cut (A : Pre X) {U V : SiteOpen X} (h : V ≤ U) (a : A.obj (op U)) : A.obj (op V) :=
  A.map (homOfLE h).op a

theorem cut_twice (A : Pre X) {U V W : SiteOpen X} (h : V ≤ U) (k : W ≤ V) (a : A.obj (op U)) :
    cut A k (cut A h a) = cut A (k.trans h) a := by
  exact (ConcreteCategory.congr_hom (A.map_comp (homOfLE h).op (homOfLE k).op) a).symm

theorem cut_refl (A : Pre X) {U : SiteOpen X} (a : A.obj (op U)) : cut A le_rfl a = a :=
  ConcreteCategory.congr_hom (A.map_id (op U)) a

def meetOpen (U V : SiteOpen X) : SiteOpen X := ⟨U.val ∩ V.val, U.property.inter V.property⟩

def emptyOpen (X : Type u) [TopologicalSpace X] : SiteOpen X := ⟨∅, isOpen_empty⟩

theorem meet_left (U V : SiteOpen X) : meetOpen U V ≤ U := inter_subset_left

theorem meet_right (U V : SiteOpen X) : meetOpen U V ≤ V := inter_subset_right

/-- Unique-gluing sheaf condition for open covers (including the empty cover) on `SiteOpen X`. -/
def CoverGluing (A : Pre X) : Prop :=
  ∀ {J : Type u} (U : SiteOpen X) (V : J → SiteOpen X)
    (sub : ∀ j, V j ≤ U) (_ : U.val ⊆ ⋃ j, (V j).val) (a : ∀ j, A.obj (op (V j)))
    (_ : ∀ i j, cut A (meet_left (V i) (V j)) (a i) = cut A (meet_right (V i) (V j)) (a j)),
    ∃! b : A.obj (op U), ∀ j, cut A (sub j) b = a j

theorem eq_on_cover (A : Pre X) (sh : CoverGluing A) {J : Type u} {U : SiteOpen X}
    (V : J → SiteOpen X) (sub : ∀ j, V j ≤ U) (cover : U.val ⊆ ⋃ j, (V j).val)
    {a b : A.obj (op U)} (h : ∀ j, cut A (sub j) a = cut A (sub j) b) : a = b := by
  have compat (i j) : cut A (meet_left (V i) (V j)) (cut A (sub i) a) =
      cut A (meet_right (V i) (V j)) (cut A (sub j) a) := by rw [cut_twice, cut_twice]
  obtain ⟨c, _, hc⟩ := sh U V sub cover (fun i => cut A (sub i) a) compat
  exact (hc a (fun _ => rfl)).trans (hc b (fun j => (h j).symm)).symm

theorem empty_unique (A : Pre X) (sh : CoverGluing A) (U : SiteOpen X) (he : U.val = ∅)
    (a b : A.obj (op U)) : a = b := by
  apply eq_on_cover A sh (J := PEmpty.{u + 1}) (U := U)
    (fun j => nomatch j) (fun j => nomatch j) _ (fun j => nomatch j)
  rw [he]; exact empty_subset _

variable (C : Charts S X) (d : SimplexCategoryᵒᵖ)

/-- Degree-`d` presheaf of locally constant supported sections on `SiteOpen X`. -/
def level : Pre X where
  obj U := Sec C U.unop.val d
  map f := (res C (leOfHom f.unop : _ ≤ _)).app d
  map_id _ := rfl
  map_comp _ _ := rfl

theorem level_sheaf : CoverGluing (level C d) := by
  intro J U V h cover a compat
  have hac (i j : J) (z) (hi : z ∈ (V i).val) (hj : z ∈ (V j).val) :
      (a i).val ⟨z, hi⟩ = (a j).val ⟨z, hj⟩ :=
    congrArg (fun s : Sec C (meetOpen (V i) (V j)).val d => s.val ⟨z, hi, hj⟩) (compat i j)
  obtain ⟨b, hb, uniq⟩ :=
    glue_sections C (fun i => (V i).val) (fun i => (V i).property) h cover a hac
  refine ⟨b, fun i => sec_ext C (fun y => hb i y.val y.property), ?_⟩
  intro c hc
  apply uniq
  intro j z hz
  exact congrArg (fun s : Sec C (V j).val d => s.val ⟨z, hz⟩) (hc j)

def domOpen (j : S.obj d) : SiteOpen X := ⟨C.dom d j, C.open_dom _ _⟩

def generator (j : S.obj d) : (level C d).obj (op (domOpen C d j)) := {
  val := fun _ => j, support := fun x => x.property
  locally := fun _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩ }

def fiberOpen {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) : SiteOpen X := by
  let T : Set X := {x | ∃ h : x ∈ U.val, s.val ⟨x, h⟩ = j}
  refine ⟨T, ?_⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x ⟨hx, e⟩
  obtain ⟨W, w, hW, hw⟩ := s.locally ⟨x, hx⟩
  exact ⟨U.val ∩ W, fun _ hy => ⟨hy.1, (hw ⟨_, hy.1⟩ hy.2).trans e⟩,
    U.property.inter w, ⟨hx, hW⟩⟩

theorem fiber_sub {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) :
    fiberOpen C d s j ≤ U :=
  fun _ ⟨h, _⟩ => h

theorem fiber_dom {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) :
    fiberOpen C d s j ≤ domOpen C d j :=
  fun _ ⟨h, e⟩ => e ▸ s.support ⟨_, h⟩

theorem fiber_cover {U : SiteOpen X} (s : Sec C U.val d) :
    U.val ⊆ ⋃ j, (fiberOpen C d s j).val :=
  fun x h => mem_iUnion.mpr ⟨s.val ⟨x, h⟩, h, rfl⟩

theorem fiber_empty {U : SiteOpen X} (s : Sec C U.val d) (i j : S.obj d) (hne : i ≠ j) :
    (meetOpen (fiberOpen C d s i) (fiberOpen C d s j)).val = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨_, e⟩, ⟨_, e'⟩⟩; exact hne (e.symm.trans e')

theorem tautological {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) :
    cut (level C d) (fiber_sub C d s j) s =
      cut (level C d) (fiber_dom C d s j) (generator C d j) := by
  apply sec_ext C
  rintro ⟨x, _, e⟩; exact e

end CoverSheaves

section SheafCoproduct

open CategoryTheory SSet Opposite Set
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ)
variable (A : Pre X) (sh : CoverGluing A) (z : ∀ j : S.obj d, A.obj (op (domOpen C d j)))

include sh in
theorem assemble_exists {U : SiteOpen X} (s : Sec C U.val d) :
    ∃! b : A.obj (op U), ∀ j,
      cut A (fiber_sub C d s j) b = cut A (fiber_dom C d s j) (z j) := by
  apply sh U (fiberOpen C d s) (fiber_sub C d s) (fiber_cover C d s)
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · exact empty_unique A sh _ (fiber_empty C d s i j h) _ _

noncomputable def assembled {U : SiteOpen X} (s : Sec C U.val d) : A.obj (op U) :=
  (assemble_exists C d A sh z s).exists.choose

theorem assembled_spec {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) :
    cut A (fiber_sub C d s j) (assembled C d A sh z s) = cut A (fiber_dom C d s j) (z j) :=
  (assemble_exists C d A sh z s).exists.choose_spec j

theorem fiber_narrow {U V : SiteOpen X} (s : Sec C U.val d) (h : V ≤ U) (j : S.obj d) :
    fiberOpen C d (cut (level C d) h s) j ≤ fiberOpen C d s j :=
  fun _ ⟨hx, e⟩ => ⟨h hx, e⟩

theorem assembled_restrict {U V : SiteOpen X} (h : V ≤ U) (s : Sec C U.val d) :
    assembled C d A sh z (cut (level C d) h s) = cut A h (assembled C d A sh z s) := by
  let t : Sec C V.val d := cut (level C d) h s
  apply eq_on_cover A sh (fiberOpen C d t) (fiber_sub C d t) (fiber_cover C d t)
  intro j
  refine (assembled_spec C d A sh z t j).trans ?_
  rw [cut_twice]
  have e := congrArg (cut A (fiber_narrow C d s h j)) (assembled_spec C d A sh z s j)
  rw [cut_twice, cut_twice] at e
  exact e.symm

noncomputable def fromCharts : level C d ⟶ A where
  app U := ↾(fun s => assembled C d A sh z (U := U.unop) s)
  naturality U V f := by
    apply ConcreteCategory.hom_ext; intro s
    exact assembled_restrict C d A sh z (leOfHom f.unop) s

def atGenerators (τ : level C d ⟶ A) (j : S.obj d) : A.obj (op (domOpen C d j)) :=
  τ.app _ (generator C d j)

theorem at_from (j : S.obj d) : atGenerators C d A (fromCharts C d A sh z) j = z j := by
  let s := generator C d j
  have h : domOpen C d j ≤ fiberOpen C d s j := fun _ hx => ⟨hx, rfl⟩
  have e := congrArg (cut A h) (assembled_spec C d A sh z s j)
  rw [cut_twice, cut_twice, cut_refl, cut_refl] at e
  exact e

theorem hom_on_sheets (τ : level C d ⟶ A) {U : SiteOpen X} (s : Sec C U.val d) (j : S.obj d) :
    cut A (fiber_sub C d s j) (τ.app _ s) =
      cut A (fiber_dom C d s j) (atGenerators C d A τ j) := by
  have h₁ := ConcreteCategory.congr_hom (τ.naturality (homOfLE (fiber_sub C d s j)).op) s
  have h₂ := ConcreteCategory.congr_hom
    (τ.naturality (homOfLE (fiber_dom C d s j)).op) (generator C d j)
  exact h₁.symm.trans ((congrArg (τ.app _) (tautological C d s j)).trans h₂)

theorem from_at (τ : level C d ⟶ A) : fromCharts C d A sh (atGenerators C d A τ) = τ := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext; intro s
  apply eq_on_cover A sh (fiberOpen C d s) (fiber_sub C d s) (fiber_cover C d s)
  intro j
  exact (assembled_spec C d A sh (atGenerators C d A τ) s j).trans
    (hom_on_sheets C d A τ s j).symm

/-- Universal property of `level C d` as the coproduct of representable chart opens in sheaves. -/
noncomputable def sheafCoproduct :
    (level C d ⟶ A) ≃ (∀ j : S.obj d, A.obj (op (domOpen C d j))) where
  toFun := atGenerators C d A
  invFun := fromCharts C d A sh
  left_inv := from_at C d A sh
  right_inv z := funext (at_from C d A sh z)

end SheafCoproduct

section SheafColimit

open CategoryTheory Limits SSet Opposite Set
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X] {S : SSet.{u}}

/-- The full subcategory of `Pre X` consisting of cover-gluing sheaves. -/
abbrev Sh (X : Type u) [TopologicalSpace X] :=
  ObjectProperty.FullSubcategory (C := Pre X) CoverGluing

/-- The universe-lifted representable presheaf of an open `U : SiteOpen X`. -/
abbrev rep (U : SiteOpen X) : Pre X := uliftYoneda.{u}.obj U

theorem rep_sheaf (B : SiteOpen X) : CoverGluing (rep B) := by
  intro J U V h cover a _
  have ub : U ≤ B := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover hx)
    exact leOfHom (a j).down hj
  have uniq {T : SiteOpen X} (a b : (rep B).obj (op T)) : a = b := by
    apply ULift.ext
    exact @Subsingleton.elim (T ⟶ B) inferInstance _ _
  exact ⟨⟨homOfLE ub⟩, fun _ => uniq _ _, fun _ _ => uniq _ _⟩

/-- The representable sheaf in `Sh X` associated to an open `U : SiteOpen X`. -/
def reprOpen (U : SiteOpen X) : Sh X := ⟨rep U, rep_sheaf U⟩

variable (C : Charts S X) (d : SimplexCategoryᵒᵖ)

/-- The degree-`d` locally constant section sheaf as an object of `Sh X`. -/
def sheafLevel : Sh X := ⟨level C d, level_sheaf C d⟩

/-- The `j`-th coproduct leg `reprOpen (domOpen C d j) ⟶ sheafLevel C d`. -/
def sheet (j : S.obj d) : reprOpen (domOpen C d j) ⟶ sheafLevel C d :=
  ObjectProperty.homMk (uliftYonedaEquiv.{u}.symm (generator C d j))

/-- The cofan of representable chart opens into `sheafLevel C d` in `Sh X`. -/
def sheetCofan : Cofan (fun j => reprOpen (domOpen C d j)) := Cofan.mk _ (sheet C d)

theorem detect (A : Sh X) (τ : sheafLevel C d ⟶ A) (j : S.obj d) :
    uliftYonedaEquiv.{u} ((sheet C d j ≫ τ).hom) = atGenerators C d A.obj τ.hom j := by
  change uliftYonedaEquiv (uliftYonedaEquiv.symm _ ≫ _) = _
  rw [uliftYonedaEquiv_comp]
  exact congrArg (τ.hom.app _)
    ((uliftYonedaEquiv.{u} (F := level C d) (X := domOpen C d j)).apply_symm_apply _)

/-- Categorical coproduct universal property of `sheafLevel C d` in `Sh X`. -/
noncomputable def sheafIsColimit : IsColimit (sheetCofan C d) := by
  let lift (t : Cofan (fun j => reprOpen (domOpen C d j))) : sheafLevel C d ⟶ t.pt :=
    ObjectProperty.homMk
      (fromCharts C d t.pt.obj t.pt.property (fun j => uliftYonedaEquiv.{u} (t.inj j).hom))
  refine Cofan.IsColimit.mk _ lift ?_ ?_
  · intro t j
    apply ObjectProperty.hom_ext
    apply uliftYonedaEquiv.{u}.injective
    change uliftYonedaEquiv ((sheet C d j ≫ lift t).hom) = _
    rw [detect]
    exact at_from C d t.pt.obj t.pt.property _ j
  · intro t m hm
    apply ObjectProperty.hom_ext
    apply (sheafCoproduct C d t.pt.obj t.pt.property).injective
    funext j
    have e := congrArg
      (fun f : reprOpen (domOpen C d j) ⟶ t.pt => uliftYonedaEquiv.{u} f.hom) (hm j)
    change uliftYonedaEquiv ((sheet C d j ≫ m).hom) = _ at e
    exact (detect C d t.pt m j).symm.trans (e.trans (at_from C d t.pt.obj t.pt.property
      (fun i => uliftYonedaEquiv.{u} (t.inj i).hom) j).symm)

end SheafColimit

section BundledSiteSheafComparison

open CategoryTheory Limits SSet Opposite Set TopologicalSpace
open scoped Simplicial

variable {X : Type u} [TopologicalSpace X]

/-- Order isomorphism between `SiteOpen X` and Mathlib's `Opens X`. -/
def siteOpenEquivOpens : SiteOpen X ≃o Opens X where
  toFun U := ⟨U.val, U.property⟩
  invFun U := ⟨U.1, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Contravariant functor `(SiteOpen X)ᵒᵖ ⥤ (Opens (TopCat.of X))ᵒᵖ`. -/
def siteOpenToOpensOp : (SiteOpen X)ᵒᵖ ⥤ (Opens (TopCat.of X))ᵒᵖ :=
  (siteOpenEquivOpens (X := X)).monotone.functor.op

/-- Contravariant functor `(Opens (TopCat.of X))ᵒᵖ ⥤ (SiteOpen X)ᵒᵖ`. -/
def opensToSiteOpenOp : (Opens (TopCat.of X))ᵒᵖ ⥤ (SiteOpen X)ᵒᵖ :=
  (siteOpenEquivOpens (X := X)).symm.monotone.functor.op

/-- The simplicial presheaf of locally constant supported sections indexed by Mathlib's `Opens X`. -/
def locOpens {S : SSet.{u}} (C : Charts S X) : (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  opensToSiteOpenOp (X := X) ⋙ locOn C

/-- `CoverGluing` agrees with Mathlib's `TopCat.Presheaf.IsSheafUniqueGluing` under the order
isomorphism `SiteOpen X ≃o Opens X`. -/
theorem coverGluing_iff_isSheafUniqueGluing (F : TopCat.Presheaf (Type u) (TopCat.of X)) :
    CoverGluing (siteOpenToOpensOp ⋙ F) ↔ F.IsSheafUniqueGluing := by
  constructor
  · intro h ι U sf hcompat
    have hcover : (siteOpenEquivOpens.symm (iSup U)).val ⊆
        ⋃ j, (siteOpenEquivOpens.symm (U j)).val := by
      show ((iSup U : Opens (TopCat.of X)) : Set X) ⊆ ⋃ j, (U j : Set X)
      rw [Opens.coe_iSup]
    exact h (siteOpenEquivOpens.symm (iSup U)) (fun j => siteOpenEquivOpens.symm (U j))
      (fun j => leOfHom (Opens.leSupr U j)) hcover sf hcompat
  · intro h J U V sub cover a compat
    let V' : J → Opens (TopCat.of X) := fun j => siteOpenEquivOpens (V j)
    let U' : Opens (TopCat.of X) := siteOpenEquivOpens U
    have hsup : iSup V' = U' := by
      apply Opens.ext
      rw [Opens.coe_iSup]
      exact Set.Subset.antisymm (Set.iUnion_subset sub) cover
    obtain ⟨b, hb, huniq⟩ := h V' a compat
    let fSub (j : J) : op U' ⟶ op (V' j) :=
      (homOfLE (sub j : V' j ≤ U')).op
    let pHom : op (iSup V') ⟶ op U' := (eqToHom hsup.symm).op
    let pInv : op U' ⟶ op (iSup V') := (eqToHom hsup).op
    have h1 (j : J) : pHom ≫ fSub j = (Opens.leSupr V' j).op := Subsingleton.elim _ _
    have h2 (j : J) : pInv ≫ (Opens.leSupr V' j).op = fSub j := Subsingleton.elim _ _
    have h3 : pInv ≫ pHom = 𝟙 (op U') := Subsingleton.elim _ _
    have hcut (j : J) (x : F.obj (op U')) :
        cut (siteOpenToOpensOp ⋙ F) (sub j) x = F.map (fSub j) x :=
      congrArg (fun f => F.map f x) (Subsingleton.elim _ _)
    refine ⟨F.map pHom b, fun j => ?_, fun c hc => ?_⟩
    · rw [hcut j]
      have hcomp := ConcreteCategory.congr_hom ((F.map_comp pHom (fSub j)).symm.trans
        (congrArg F.map (h1 j))) b
      exact hcomp.trans (hb j)
    · have hc' : F.IsGluing V' a (F.map pInv c) := by
        intro j
        have hcomp := ConcreteCategory.congr_hom ((F.map_comp pInv (Opens.leSupr V' j).op).symm.trans
          (congrArg F.map (h2 j))) c
        exact hcomp.trans ((hcut j c).symm.trans (hc j))
      have hbc := huniq (F.map pInv c) hc'
      have hinv := ConcreteCategory.congr_hom ((F.map_comp pInv pHom).symm.trans
        ((congrArg F.map h3).trans (F.map_id (op U')))) c
      exact hinv.symm.trans (congrArg (F.map pHom) hbc)

/-- `CoverGluing` agrees with Mathlib's bundled site-sheaf condition `TopCat.Presheaf.IsSheaf`. -/
theorem coverGluing_iff_isSheaf (F : TopCat.Presheaf (Type u) (TopCat.of X)) :
    CoverGluing (siteOpenToOpensOp ⋙ F) ↔ F.IsSheaf :=
  (coverGluing_iff_isSheafUniqueGluing F).trans
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F).symm

theorem siteOpenToOpensOp_comp_opensToSiteOpenOp :
    siteOpenToOpensOp (X := X) ⋙ opensToSiteOpenOp (X := X) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- `CoverGluing` on `Pre X` is equivalent to `TopCat.Presheaf.IsSheaf` after transport to
`Opens (TopCat.of X)`. -/
theorem coverGluing_iff_isSheaf_opens (A : Pre X) :
    CoverGluing A ↔ TopCat.Presheaf.IsSheaf (X := TopCat.of X) (opensToSiteOpenOp ⋙ A) := by
  have h : siteOpenToOpensOp ⋙ opensToSiteOpenOp ⋙ A = A := by
    rw [← Functor.assoc, siteOpenToOpensOp_comp_opensToSiteOpenOp, Functor.id_comp]
  rw [← coverGluing_iff_isSheaf, h]

/-- Functor transporting `HCFMatching.Sh X` to `TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def shToTopCatSheaf : Sh X ⥤ TopCat.Sheaf (Type u) (TopCat.of X) where
  obj A := ⟨opensToSiteOpenOp ⋙ A.obj, (coverGluing_iff_isSheaf_opens A.obj).1 A.property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft opensToSiteOpenOp f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext; rfl

/-- Functor transporting `TopCat.Sheaf (Type u) (TopCat.of X)` to `HCFMatching.Sh X`. -/
def topCatSheafToSh : TopCat.Sheaf (Type u) (TopCat.of X) ⥤ Sh X where
  obj F := ⟨siteOpenToOpensOp ⋙ F.obj, (coverGluing_iff_isSheaf F.obj).2 F.property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft siteOpenToOpensOp f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext; rfl

/-- Equivalence between `HCFMatching.Sh X` and Mathlib's bundled site-sheaf category
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def shEquivTopCatSheaf : Sh X ≌ TopCat.Sheaf (Type u) (TopCat.of X) where
  functor := shToTopCatSheaf
  inverse := topCatSheafToSh
  unitIso := NatIso.ofComponents
    (fun A => {
      hom := ObjectProperty.homMk {
        app U := 𝟙 (A.obj.obj U)
        naturality _ _ f := by
          have hf : opensToSiteOpenOp.map (siteOpenToOpensOp.map f) = f := Subsingleton.elim _ _
          show A.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ A.obj.map (opensToSiteOpenOp.map (siteOpenToOpensOp.map f))
          rw [hf, Category.comp_id, Category.id_comp]; rfl }
      inv := ObjectProperty.homMk {
        app U := 𝟙 (A.obj.obj U)
        naturality _ _ f := by
          have hf : opensToSiteOpenOp.map (siteOpenToOpensOp.map f) = f := Subsingleton.elim _ _
          show A.obj.map (opensToSiteOpenOp.map (siteOpenToOpensOp.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ A.obj.map f
          rw [hf, Category.comp_id, Category.id_comp]; rfl }
      hom_inv_id := by apply ObjectProperty.hom_ext; ext; rfl
      inv_hom_id := by apply ObjectProperty.hom_ext; ext; rfl })
    (fun _ => by apply ObjectProperty.hom_ext; ext; rfl)
  counitIso := NatIso.ofComponents
    (fun F => {
      hom := ObjectProperty.homMk {
        app U := 𝟙 (F.obj.obj U)
        naturality _ _ f := by
          have hf : siteOpenToOpensOp.map (opensToSiteOpenOp.map f) = f := Subsingleton.elim _ _
          show F.obj.map (siteOpenToOpensOp.map (opensToSiteOpenOp.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map f
          rw [hf, Category.comp_id, Category.id_comp]; rfl }
      inv := ObjectProperty.homMk {
        app U := 𝟙 (F.obj.obj U)
        naturality _ _ f := by
          have hf : siteOpenToOpensOp.map (opensToSiteOpenOp.map f) = f := Subsingleton.elim _ _
          show F.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map (siteOpenToOpensOp.map (opensToSiteOpenOp.map f))
          rw [hf, Category.comp_id, Category.id_comp]; rfl }
      hom_inv_id := by apply ObjectProperty.hom_ext; ext; rfl
      inv_hom_id := by apply ObjectProperty.hom_ext; ext; rfl })
    (fun _ => by apply ObjectProperty.hom_ext; ext; rfl)
  functor_unitIso_comp _ := by apply ObjectProperty.hom_ext; ext; rfl

/-- The degree-`d` presheaf of locally constant supported sections on `Opens (TopCat.of X)`. -/
def topCatLevel {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) :
    TopCat.Presheaf (Type u) (TopCat.of X) :=
  opensToSiteOpenOp ⋙ level C d

theorem topCatLevel_isSheaf {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) :
    (topCatLevel C d).IsSheaf :=
  (coverGluing_iff_isSheaf_opens (level C d)).1 (level_sheaf C d)

/-- The degree-`d` locally constant section sheaf as an object of
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def topCatSheafLevel {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) :
    TopCat.Sheaf (Type u) (TopCat.of X) :=
  shEquivTopCatSheaf.functor.obj (sheafLevel C d)

theorem uliftYoneda_opens_isSheaf (U : Opens (TopCat.of X)) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of X) (uliftYoneda.{u}.obj U) := by
  rw [← coverGluing_iff_isSheaf]
  intro J V W h cover a _
  have ub : V ≤ siteOpenEquivOpens.symm U := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover hx)
    exact leOfHom (a j).down hj
  have uniq {T : SiteOpen X} (a b : (siteOpenToOpensOp ⋙ uliftYoneda.{u}.obj U).obj (op T)) :
      a = b := by
    apply ULift.ext
    exact @Subsingleton.elim (siteOpenEquivOpens T ⟶ U) inferInstance _ _
  exact ⟨⟨homOfLE ub⟩, fun _ => uniq _ _, fun _ _ => uniq _ _⟩

/-- The universe-lifted representable sheaf of an open `U : Opens (TopCat.of X)` in
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def topCatReprOpen (U : Opens (TopCat.of X)) : TopCat.Sheaf (Type u) (TopCat.of X) :=
  ⟨uliftYoneda.{u}.obj U, uliftYoneda_opens_isSheaf U⟩

/-- Identification of the transported representable sheaf `shEquivTopCatSheaf (reprOpen U)` with
the literal Mathlib representable sheaf `topCatReprOpen (siteOpenEquivOpens U)`. -/
def topCatReprOpenIso (U : SiteOpen X) :
    shEquivTopCatSheaf.functor.obj (reprOpen U) ≅ topCatReprOpen (siteOpenEquivOpens U) where
  hom := ObjectProperty.homMk {
    app V := ↾(fun (f : ULift.{u} (siteOpenEquivOpens.symm V.unop ⟶ U)) =>
      (ULift.up (homOfLE (leOfHom f.down) : V.unop ⟶ siteOpenEquivOpens U) :
        ULift.{u} (V.unop ⟶ siteOpenEquivOpens U)))
    naturality _ _ _ := by
      ext x; apply ULift.ext
      exact @Subsingleton.elim (_ ⟶ siteOpenEquivOpens U) inferInstance _ _ }
  inv := ObjectProperty.homMk {
    app V := ↾(fun (f : ULift.{u} (V.unop ⟶ siteOpenEquivOpens U)) =>
      (ULift.up (homOfLE (leOfHom f.down) : siteOpenEquivOpens.symm V.unop ⟶ U) :
        ULift.{u} (siteOpenEquivOpens.symm V.unop ⟶ U)))
    naturality _ _ _ := by
      ext x; apply ULift.ext
      exact @Subsingleton.elim (_ ⟶ U) inferInstance _ _ }
  hom_inv_id := by
    apply ObjectProperty.hom_ext; ext x; apply ULift.ext
    exact @Subsingleton.elim (_ ⟶ U) inferInstance _ _
  inv_hom_id := by
    apply ObjectProperty.hom_ext; ext x; apply ULift.ext
    exact @Subsingleton.elim (_ ⟶ siteOpenEquivOpens U) inferInstance _ _

/-- The `j`-th coproduct leg from `topCatReprOpen` into `topCatSheafLevel C d` in
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def topCatSheet {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) (j : S.obj d) :
    topCatReprOpen (siteOpenEquivOpens (domOpen C d j)) ⟶ topCatSheafLevel C d :=
  (topCatReprOpenIso (domOpen C d j)).inv ≫ shEquivTopCatSheaf.functor.map (sheet C d j)

/-- The cofan of literal representable sheaves into `topCatSheafLevel C d` in
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
def topCatSheetCofan {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) :
    Cofan (fun j : S.obj d => topCatReprOpen (siteOpenEquivOpens (domOpen C d j))) :=
  Cofan.mk (topCatSheafLevel C d) (topCatSheet C d)

/-- `topCatSheafLevel C d` is a categorical coproduct of the literal representable sheaves
`topCatReprOpen (siteOpenEquivOpens (domOpen C d j))` in Mathlib's bundled site-sheaf category
`TopCat.Sheaf (Type u) (TopCat.of X)`. -/
noncomputable def topCatSheafIsColimit {S : SSet.{u}} (C : Charts S X) (d : SimplexCategoryᵒᵖ) :
    IsColimit (topCatSheetCofan C d) := by
  let e : Discrete.functor (fun j : S.obj d => reprOpen (domOpen C d j)) ⋙
        shEquivTopCatSheaf.functor ≅
      Discrete.functor (fun j : S.obj d =>
        topCatReprOpen (siteOpenEquivOpens (domOpen C d j))) :=
    Discrete.natIso (fun j => topCatReprOpenIso (domOpen C d j.as))
  let hc : IsColimit (shEquivTopCatSheaf.functor.mapCocone (sheetCofan C d)) :=
    isColimitOfPreserves shEquivTopCatSheaf.functor (sheafIsColimit C d)
  refine (IsColimit.precomposeHomEquiv e (topCatSheetCofan C d)).1 ?_
  refine IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) (fun j => ?_))
  cases j with | mk j =>
  show shEquivTopCatSheaf.functor.map (sheet C d j) ≫ 𝟙 _ =
    (topCatReprOpenIso (domOpen C d j)).hom ≫
      (topCatReprOpenIso (domOpen C d j)).inv ≫ shEquivTopCatSheaf.functor.map (sheet C d j)
  rw [Category.comp_id, Iso.hom_inv_id_assoc]

end BundledSiteSheafComparison

end HCFMatching

end HigherToposTheory
