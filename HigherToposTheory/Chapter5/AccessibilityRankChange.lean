module

public import HigherToposTheory.Chapter5.CompactGeneratorCofinality
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Compact stages for a change of accessibility rank

The compact stages in the proof of [HTT Proposition 5.4.2.9](
https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444) are colimits
of actual small diagrams in the original compact generators.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u uObj uHom uIndex

namespace HigherToposTheory

noncomputable section

/-- Simplicial shapes with all degrees contained in a fixed set.
The maps are the actual restriction functions between the indicated subsets. -/
structure BoundedSimplicialShape (T : Type u) where
  degree : SimplexCategoryᵒᵖ → Set T
  restrict {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) : degree a → degree b
  restrict_id (a : SimplexCategoryᵒᵖ) (x : degree a) : restrict (𝟙 a) x = x
  restrict_comp {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : degree a) :
    restrict (f ≫ g) x = restrict g (restrict f x)

/-- Interpret the bounded shape by its restriction functions. -/
def BoundedSimplicialShape.toSSet {T : Type u} (J : BoundedSimplicialShape T) : SSet.{u} where
  obj a := J.degree a
  map f := TypeCat.ofHom (J.restrict f)
  map_id a := ConcreteCategory.hom_ext _ _ (J.restrict_id a)
  map_comp f g := ConcreteCategory.hom_ext _ _ (J.restrict_comp f g)

/-- An isomorphic constrained shape obtained by taking the range of each
chosen degreewise embedding. -/
private def BoundedSimplicialShape.ofEmbeddings {T : Type u} {K : SSet.{u}}
    (e : ∀ d, K.obj d ↪ T) : BoundedSimplicialShape T :=
  let E (d) := Equiv.ofInjective (e d) (e d).injective
  { degree := fun d ↦ Set.range (e d)
    restrict := fun {a b} f x ↦ E b (K.map f ((E a).symm x))
    restrict_id := fun a x ↦ by simp
    restrict_comp := fun f g x ↦ by simp }

private def BoundedSimplicialShape.ofEmbeddingsIso {T : Type u} {K : SSet.{u}}
    (e : ∀ d, K.obj d ↪ T) : K ≅ (BoundedSimplicialShape.ofEmbeddings e).toSSet :=
  NatIso.ofComponents (fun d ↦ (Equiv.ofInjective (e d) (e d).injective).toIso) (by
    intro a b f
    apply ConcreteCategory.hom_ext
    intro x
    change _ = Equiv.ofInjective (e b) (e b).injective
      (K.map f ((Equiv.ofInjective (e a) (e a).injective).symm
        (Equiv.ofInjective (e a) (e a).injective x)))
    rw [Equiv.symm_apply_apply]
    rfl)

/-- A small simplicial set at a regular cardinal can be presented using subsets
of a single set of that cardinality. -/
theorem exists_boundedSimplicialShape {K : SSet.{u}} {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hK : IsKappaSmall K τ) :
    ∃ J : BoundedSimplicialShape τ.out, Nonempty (K ≅ J.toSSet) := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  have h (d : SimplexCategoryᵒᵖ) : Nonempty (K.obj d ↪ τ.out) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_out]
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1
      (hasCardinalLT_degree_of_isKappaSmall hK d.unop.len)).le
  let e d := Classical.choice (h d)
  exact ⟨BoundedSimplicialShape.ofEmbeddings e, ⟨BoundedSimplicialShape.ofEmbeddingsIso e⟩⟩


instance boundedSimplicialShape_small {T : Type u} (J : BoundedSimplicialShape T) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj J.toSSet) := fun d ↦
  inferInstanceAs (Small.{u} (ULift.{u + 1} (J.toSSet.obj d)))

/-- The indexing type for chosen stage colimits. Each element includes a
literal diagram into the old generator category. -/
abbrev CompactStageDiagram (G : SSet.{u + 1}) (κ τ : Cardinal.{u}) :=
  {p : Σ J : BoundedSimplicialShape τ.out, ((SSet.uliftFunctor.{u + 1, u}).obj J.toSSet ⟶ G) //
    IsKappaSmall ((SSet.uliftFunctor.{u + 1, u}).obj p.1.toSSet) τ ∧ IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj p.1.toSSet) κ}

instance {G : SSet.{u + 1}} [FunctorToTypes.Small.{u} G] {κ τ : Cardinal.{u}} :
    Small.{u} (CompactStageDiagram G κ τ) := by
  let (J : BoundedSimplicialShape τ.out) : Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj J.toSSet ⟶ G) :=
    small_simplicialHom _ _
  unfold CompactStageDiagram
  infer_instance

/-- Every actual small diagram with the two cardinal conditions is represented
by a bounded shape; its map is the original map composed with the shape isomorphism. -/
theorem exists_compactStageDiagram {G K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {κ τ : Cardinal.{u}} (hτ : τ.IsRegular) (hK : IsKappaSmall K τ) (hF : IsKappaFiltered K κ)
    (p : K ⟶ G) :
    ∃ (s : CompactStageDiagram G κ τ) (e : (SSet.uliftFunctor.{u + 1, u}).obj s.val.1.toSSet ≅ K),
      s.val.2 = e.hom ≫ p := by
  let B := FunctorToTypes.shrink.{u} K
  let k := simplicialShrinkLiftIso K
  have hB : IsKappaSmall B τ := (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff B τ).1 (IsKappaSmall.of_mono hK k.hom)
  obtain ⟨T, ⟨a⟩⟩ := exists_boundedSimplicialShape hτ hB
  let e := (SSet.uliftFunctor.{u + 1, u}).mapIso a.symm ≪≫ k
  exact ⟨⟨⟨T, e.hom ≫ p⟩, IsKappaSmall.of_mono hK e.hom,
    (isKappaFiltered_iff_of_iso e κ).2 hF⟩, e, rfl⟩

/-- A specified colimit for every bounded diagram of old generators. -/
structure CompactStageColimits {G C : SSet.{u + 1}} (i : G ⟶ C) (κ τ : Cardinal.{u}) where
  cone (s : CompactStageDiagram G κ τ) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj s.val.1.toSSet) ⟶ C
  base (s : CompactStageDiagram G κ τ) :
    simplicialRightConeDiagram.app _ ≫ cone s = s.val.2 ≫ i
  isColimit (s : CompactStageDiagram G κ τ) : IsColimitDiagram (cone s)

/-- Choose the original colimit cones using the given smaller-rank colimits. -/
def CompactStageColimits.ofHasColimits {G C : SSet.{u + 1}} (i : G ⟶ C) {κ τ : Cardinal.{u}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u}
      C κ) : CompactStageColimits i κ τ where
  cone s := Classical.choose (hC s.property.2 (s.val.2 ≫ i))
  base s := (Classical.choose_spec (hC s.property.2 (s.val.2 ≫ i))).1
  isColimit s := (Classical.choose_spec (hC s.property.2 (s.val.2 ≫ i))).2

variable {G C : SSet.{u + 1}} {i : G ⟶ C} {κ τ : Cardinal.{u}}

/-- The chosen stage apex is the vertex of the original colimit cone. -/
@[expose] def CompactStageColimits.apex (a : CompactStageColimits i κ τ) (s : CompactStageDiagram G κ τ) :
    C _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ a.cone s)

/-- The full subcategory spanned by the specified stage representatives. -/
abbrev CompactStageColimits.core (a : CompactStageColimits i κ τ) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range a.apex)

/-- The ambient map fibers used in the size argument. A bound on these
fibers controls actual simplices with prescribed vertices. -/
@[expose] def HasSmallFixedVertexSimplices (C : SSet.{u + 1}) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (vertices : (⦋0⦌ ⟶ d.unop) → C _⦋0⦌),
    Small.{u} {x : C.obj d // ∀ f : ⦋0⦌ ⟶ d.unop, C.map f.op x = vertices f}

/-- The original maps out of a small shape with prescribed vertex labels
are small. Each map is determined by its actual simplex labels. -/
theorem HasSmallFixedVertexSimplices.small_maps {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hC : HasSmallFixedVertexSimplices C) (v : K _⦋0⦌ → C _⦋0⦌) :
    Small.{u} {g : K ⟶ C // ∀ x : K _⦋0⦌, g.app (op ⦋0⦌) x = v x} := by
  let labels (d : SimplexCategoryᵒᵖ) (x : K.obj d) (f : ⦋0⦌ ⟶ d.unop) := v (K.map f.op x)
  let row (d : SimplexCategoryᵒᵖ) (x : K.obj d) :=
    {z : C.obj d // ∀ f : ⦋0⦌ ⟶ d.unop, C.map f.op z = labels d x f}
  let (d : SimplexCategoryᵒᵖ) (x : K.obj d) : Small.{u} (row d x) := hC d (labels d x)
  let encode (g : {g : K ⟶ C // ∀ x : K _⦋0⦌, g.app (op ⦋0⦌) x = v x})
      (d : SimplexCategoryᵒᵖ) (x : K.obj d) : row d x :=
    ⟨g.val.app d x, fun f ↦ by rw [← g.val.naturality_apply]; exact g.property _⟩
  apply small_of_injective (f := encode)
  intro f g h
  apply Subtype.ext
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg Subtype.val (congrFun (congrFun h d) x)

open LeanFormalizations.Quasicategories in
/-- Local smallness in the original right mapping-space model. The
simplex bound is obtained from the two literal endpoint restrictions. -/
theorem HasSmallFixedVertexSimplices.small_rightMappingSpace
    (hC : HasSmallFixedVertexSimplices C) (x y : C _⦋0⦌) :
    FunctorToTypes.Small.{u} (rightMappingSpace x y) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let T := (Δ[n] : SSet.{u + 1})
    let R := simplicialRightCone T
    let : FunctorToTypes.Small.{u} R := fun d ↦
      let e := (uliftStdIso.{u, u + 1} ⦋n + 1⦌).app d
      small_of_injective (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.trans
        (e.symm.toEquiv.trans Equiv.ulift)).injective
    let M := {g : R ⟶ C // simplicialJoinInl T Δ[0] ≫ g = SSet.const x ∧
      simplicialJoinInr T Δ[0] ≫ g = SSet.const y}
    let e : (rightMappingSpace x y) _⦋n⦌ ≃ M :=
      SSet.yonedaEquiv.symm.trans (rightMappingSpaceHomEquiv T x y)
    by_cases h : Nonempty M
    · let g₀ := Classical.choice h
      let := hC.small_maps (K := R) (g₀.val.app (op ⦋0⦌))
      let F := {f : R ⟶ C // ∀ z : R _⦋0⦌, f.app (op ⦋0⦌) z = g₀.val.app (op ⦋0⦌) z}
      let bound (g : M) : F := ⟨g.val, fun z ↦ by
        rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u + 1}) z with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (g.property.1.trans g₀.property.1.symm) (op ⦋0⦌)) w
        · exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (g.property.2.trans g₀.property.2.symm) (op ⦋0⦌)) w⟩
      let : Small.{u} M := small_of_injective (f := bound)
        (fun _ _ hh ↦ Subtype.ext (congrArg (fun f : F ↦ f.val) hh))
      exact small_of_injective e.injective
    · let : IsEmpty M := not_nonempty_iff.mp h
      exact small_of_injective (f := fun _ : (rightMappingSpace x y) _⦋n⦌ ↦ PUnit.unit)
        (fun a _ _ ↦ isEmptyElim (e a))

/-- A full subcategory with small vertex type and small ambient fibers over
prescribed vertices has small degrees. -/
theorem degreewiseSmall_fullSubcategory {C : SSet.{u + 1}} (hC : HasSmallFixedVertexSimplices C)
    (P : ObjectProperty C.HomotopyCategory)
    [Small.{u} ((fullSubcategory C P : SSet.{u + 1}) _⦋0⦌)] :
    FunctorToTypes.Small.{u} (fullSubcategory C P : SSet.{u + 1}) := by
  let D := (fullSubcategory C P : SSet.{u + 1})
  intro d
  let Labels := (⦋0⦌ ⟶ d.unop) → D _⦋0⦌
  let Fiber (labels : Labels) := {x : C.obj d //
    ∀ f : ⦋0⦌ ⟶ d.unop, C.map f.op x = (labels f).val}
  let (l : Labels) : Small.{u} (Fiber l) := hC d fun f ↦ (l f).val
  let encode (x : D.obj d) : Σ l : Labels, Fiber l :=
    ⟨fun f ↦ D.map f.op x, ⟨x.val, fun _ ↦ rfl⟩⟩
  apply small_of_injective (f := encode)
  intro x y h
  exact Subtype.ext (congrArg (fun z : Σ l : Labels, Fiber l ↦ z.2.val) h)

/-- The full core, including its actual maps, is small in the mapping
universe. Each vertex is the apex of a diagram from the small indexing type. -/
theorem CompactStageColimits.degreewiseSmall_core [FunctorToTypes.Small.{u} G]
    (a : CompactStageColimits i κ τ) (hC : HasSmallFixedVertexSimplices C) :
    FunctorToTypes.Small.{u} (a.core : SSet.{u + 1}) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range a.apex
  let vertex (s : CompactStageDiagram G κ τ) : (a.core : SSet.{u + 1}) _⦋0⦌ :=
    ⟨a.apex s, (mem_fullSubcategory_obj_zero P _).2 ⟨s, rfl⟩⟩
  have h : Function.Surjective vertex := by
    intro x
    obtain ⟨s, hs⟩ := (mem_fullSubcategory_obj_zero P x.val).1 x.property
    exact ⟨s, Subtype.ext hs⟩
  let : Small.{u} ((a.core : SSet.{u + 1}) _⦋0⦌) := small_of_surjective h
  exact degreewiseSmall_fullSubcategory hC P

/-- The full core is the universe lift of a small simplicial set. -/
theorem CompactStageColimits.exists_small_core [FunctorToTypes.Small.{u} G]
    (a : CompactStageColimits i κ τ) (hC : HasSmallFixedVertexSimplices C) :
    ∃ B : SSet.{u}, Nonempty ((SSet.uliftFunctor.{u + 1, u}).obj B ≅
      (a.core : SSet.{u + 1})) := by
  let := a.degreewiseSmall_core hC
  exact ⟨FunctorToTypes.shrink.{u} _, ⟨simplicialShrinkLiftIso _⟩⟩

private theorem apex_eq_projection {L C : SSet.{u + 1}} {p : L ⟶ C}
    (z : (simplicialUndercategory p) _⦋0⦌) :
    simplicialRightConePoint.app L ≫ (simplicialUndercategoryVertexEquiv p z).val =
      SSet.yonedaEquiv.symm z ≫ simplicialUndercategoryProjection p := by
  rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryVertexEquiv_apply_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The apex of an arbitrary actual stage cone is equivalent to a chosen
representative. The comparison projects the isomorphism between the two
colimit objects of the undercategory of the reindexed original diagram. -/
theorem CompactStageColimits.exists_iso_apex [C.Quasicategory]
    (a : CompactStageColimits i κ τ) (hτ : τ.IsRegular)
    {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] (hL : IsKappaSmall L τ)
    (hF : IsKappaFiltered L κ) (p : L ⟶ G) (c : simplicialRightCone L ⟶ C)
    (hbase : simplicialRightConeDiagram.app L ≫ c = p ≫ i) (hc : IsColimitDiagram c) :
    ∃ s : CompactStageDiagram G κ τ,
      Nonempty (SSet.HomotopyCategory.mk (a.apex s) ≅
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ c))) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨s, e, he⟩ := exists_compactStageDiagram hτ hL hF p
  let L' := U.obj s.val.1.toSSet
  let p' := s.val.2 ≫ i
  let b := simplicialRightConeFunctor.map e.hom ≫ c
  have hb : simplicialRightConeDiagram.app L' ≫ b = p' := by
    dsimp only [b, p']
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.hom, Functor.id_map,
      Category.assoc, hbase, he, Category.assoc]
  have hbc := ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff c).2 hc
  let x := (simplicialUndercategoryVertexEquiv p').symm ⟨a.cone s, a.base s⟩
  let y := (simplicialUndercategoryVertexEquiv p').symm ⟨b, hb⟩
  have hx : (simplicialUndercategoryVertexEquiv p' x).val = a.cone s :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p').apply_symm_apply _)
  have hy : (simplicialUndercategoryVertexEquiv p' y).val = b :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p').apply_symm_apply _)
  have hxc : IsInfinityColimit p' x :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (hx ▸ a.isColimit s)
  have hyc : IsInfinityColimit p' y :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (hy ▸ hbc)
  let : (simplicialUndercategory p').Quasicategory := quasicategory_simplicialUndercategory p'
  obtain ⟨hxInit⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hxc).isInitial_homotopyCategory
  obtain ⟨hyInit⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hyc).isInitial_homotopyCategory
  let π := simplicialUndercategoryProjection p'
  have hx' : π.app (op ⦋0⦌) x = a.apex s := by
    have h := apex_eq_projection x
    rw [hx] at h
    simpa only [CompactStageColimits.apex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
      (congrArg SSet.yonedaEquiv h).symm
  have hy' : π.app (op ⦋0⦌) y = SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ c) := by
    have h := apex_eq_projection y
    rw [hy, show simplicialRightConePoint.app L' ≫ b = simplicialRightConePoint.app L ≫ c by
      dsimp only [b]
      rw [← Category.assoc, ← simplicialRightConePoint.naturality e.hom]
      rfl] at h
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using (congrArg SSet.yonedaEquiv h).symm
  exact ⟨s, ⟨(eqToIso (congrArg SSet.HomotopyCategory.mk hx'.symm)) ≪≫
    (SSet.mapHomotopyCategory π).mapIso (hxInit.uniqueUpToIso hyInit) ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hy')⟩⟩

/-- The actual homotopy-category homs are small: every class comes from
an edge in the small ambient fiber over the two fixed vertices. -/
theorem small_homotopyCategory_hom_of_smallFixedVertexSimplices [C.Quasicategory]
    (hC : HasSmallFixedVertexSimplices C) (x y : C.HomotopyCategory) :
    Small.{u} (x ⟶ y) := by
  let a := SSet.HomotopyCategory.objEquiv x
  let b := SSet.HomotopyCategory.objEquiv y
  let labels (f : ⦋0⦌ ⟶ ⦋1⦌) := if f.toOrderHom 0 = 0 then a else b
  let := hC (op ⦋1⦌) labels
  let encode (e : C.Edge a b) :
      {z : C _⦋1⦌ // ∀ f : ⦋0⦌ ⟶ ⦋1⦌, C.map f.op z = labels f} :=
    ⟨e.edge, fun f ↦ by
      have h : f = SimplexCategory.δ 1 ∨ f = SimplexCategory.δ 0 := by
        rcases Fin.eq_zero_or_eq_succ (f.toOrderHom 0) with h | ⟨k, h⟩
        · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ (h.trans (by decide)))
        · have hk : k = 0 := Subsingleton.elim _ _
          exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ (by rw [h, hk]; decide))
      rcases h with rfl | rfl
      · exact e.src_eq.trans (ite_eq_left (by decide)).symm
      · exact e.tgt_eq.trans (ite_eq_right (by decide)).symm⟩
  let : Small.{u} (C.Edge a b) :=
    small_of_injective (f := encode) (fun _ _ h ↦ SSet.Edge.ext (congrArg Subtype.val h))
  have hs : Function.Surjective (fun e : C.Edge a b ↦ SSet.HomotopyCategory.homMk e) := by
    intro f
    exact LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  exact small_of_surjective hs

/-- Two retractions with the same split endomorphism have isomorphic
retract objects. -/
private def isoOfRetraction {B : Type*} [Category B] {a b c : B}
    (r : Retract a c) (s : Retract b c) (h : r.r ≫ r.i = s.r ≫ s.i) : a ≅ b where
  hom := r.i ≫ s.r
  inv := s.i ≫ r.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc s.r, ← h, Category.assoc, r.retract, Category.comp_id, r.retract]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r.r, h, Category.assoc, s.retract, Category.comp_id, s.retract]

/-- Retracts of a small family of objects in a locally small category admit
a small family of representatives. The labels are actual split endomorphisms. -/
theorem exists_small_retraction_representatives {B : Type uObj} [Category.{uHom} B] {A : Type uIndex}
    [Small.{u} A] (a : A → B) (h : ∀ j, Small.{u} (a j ⟶ a j)) :
    ∃ (T : Type (max uIndex uHom)) (_ : Small.{u} T) (b : T → B),
      (∀ j, ∃ k, Nonempty (Retract (b j) (a k))) ∧
      ∀ x k, Nonempty (Retract x (a k)) → ∃ j, Nonempty (b j ≅ x) := by
  let T := Σ j : A, {e : a j ⟶ a j // ∃ x : B, ∃ r : Retract x (a j), r.r ≫ r.i = e}
  let (j : A) : Small.{u} (a j ⟶ a j) := h j
  let b (t : T) := Classical.choose t.2.property
  have hb (t : T) : ∃ r : Retract (b t) (a t.1), r.r ≫ r.i = t.2.val :=
    Classical.choose_spec t.2.property
  refine ⟨T, inferInstance, b, fun t ↦ ⟨t.1, (hb t).elim fun r _ ↦ ⟨r⟩⟩, ?_⟩
  rintro x j ⟨r⟩
  let t : T := ⟨j, r.r ≫ r.i, x, r, rfl⟩
  obtain ⟨s, hs⟩ := hb t
  exact ⟨t, ⟨isoOfRetraction s r hs⟩⟩

/-- The size bound on fixed vertices restricts along an actual monomorphism. -/
theorem HasSmallFixedVertexSimplices.of_mono {D : SSet.{u + 1}}
    (hC : HasSmallFixedVertexSimplices C) (j : D ⟶ C) [Mono j] :
    HasSmallFixedVertexSimplices D := by
  intro d v
  let : Small.{u} {b : C.obj d //
      ∀ f : ⦋0⦌ ⟶ d.unop, C.map f.op b = j.app (op ⦋0⦌) (v f)} := hC d _
  let encode (x : {a : D.obj d // ∀ f : ⦋0⦌ ⟶ d.unop, D.map f.op a = v f}) :
      {b : C.obj d // ∀ f : ⦋0⦌ ⟶ d.unop, C.map f.op b = j.app (op ⦋0⦌) (v f)} :=
    ⟨j.app d x.val, fun f ↦ by rw [← j.naturality_apply, x.property]⟩
  apply small_of_injective (f := encode)
  intro x y h
  apply Subtype.ext
  exact (mono_iff_injective (j.app d)).1 inferInstance (congrArg Subtype.val h)

/-- Choose a small model as the full subcategory on a small family of
representatives. Its map to the original category is a categorical
equivalence induced by the inclusion. -/
theorem exists_small_model_of_representatives [C.Quasicategory]
    (hC : HasSmallFixedVertexSimplices C) {A : Type uIndex} [Small.{u} A]
    (r : A → C.HomotopyCategory)
    (hr : ∀ x, ∃ a, Nonempty (r a ≅ x)) :
    ∃ (B : SSet.{u}) (f : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ C),
      ((SSet.uliftFunctor.{u + 1, u}).obj B).Quasicategory ∧ categoricalEquivalences f := by
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ x ∈ Set.range r
  let D := fullSubcategory C P
  let label (a : A) : (D : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.HomotopyCategory.objEquiv (r a), (mem_fullSubcategory_obj_zero P _).2
      ⟨a, SSet.HomotopyCategory.objEquiv.symm_apply_apply _ |>.symm⟩⟩
  have hs : Function.Surjective label := by
    intro x
    obtain ⟨a, ha⟩ := (mem_fullSubcategory_obj_zero P x.val).1 x.property
    exact ⟨a, Subtype.ext (congrArg SSet.HomotopyCategory.objEquiv ha)⟩
  let : Small.{u} ((D : SSet.{u + 1}) _⦋0⦌) := small_of_surjective hs
  let := degreewiseSmall_fullSubcategory hC P
  let B := FunctorToTypes.shrink.{u} (D : SSet.{u + 1})
  let e := simplicialShrinkLiftIso (D : SSet.{u + 1})
  have he : categoricalEquivalences D.ι := by
    rw [LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun x ↦ ?_⟩, fun x y ↦ ?_⟩
    · obtain ⟨a, h⟩ := hr x
      exact ⟨SSet.HomotopyCategory.mk (label a), h⟩
    · let := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
      exact hasSimplicialHomotopyInverse_of_isIso _
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact ⟨B, e.hom ≫ D.ι, quasicategory_of_innerFibration e.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he⟩

/-- The homotopy category of the full subcategory reflects isomorphisms
between the corresponding ambient vertices. -/
theorem nonempty_iso_fullSubcategory_of_iso [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌)
    (e : SSet.HomotopyCategory.mk x.val ≅ SSet.HomotopyCategory.mk y.val) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  obtain ⟨h⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  exact ⟨h.preimageIso e⟩

end

end HigherToposTheory
