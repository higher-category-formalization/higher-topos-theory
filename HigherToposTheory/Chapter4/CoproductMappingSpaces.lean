module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.ConstantConeFamilies
public import HigherToposTheory.Chapter5.KanHomotopyProducts
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter5.ConstantConeFamilies
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.CoproductDiagramLegs

/-!
# Coproducts and products of mapping spaces

[HTT §4.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=311) (April 9, 2017, printed
p. 293, the paragraph before Proposition 4.4.1.1). Let `C` be an ∞-category and let `{X_α}` be a
family of objects of `C` indexed by a set `A`. A cone over the family is an object `X` with
morphisms `φ_α : X_α ⟶ X`. The source states that `X` is a coproduct of the family if and only
if the map

`Map(X, z) ⟶ ∏_α Map(X_α, z)`

is an isomorphism in the homotopy category `H` of spaces for every object `z`. This is
`isCoproductDiagram_iff_isIso_cylinderPrecomposition`. The mapping spaces are the Kan complexes
`cylinderMappingFiber`, the product is the product of simplicial sets, and the components of the
map are the precompositions with the legs of the cone (`cylinderPrecomposition`), defined by the
composition law `cylinderPostcomposition` of mapping spaces.

The proof uses the criterion of HTT Lemma 4.2.4.3
(`isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition`): a cone `q`
on a simplicial set `K` is a colimit diagram if and only if the comparison maps from `Map(X, z)`
to the space of morphisms from the diagram of `q` to the constant diagram at `z` are homotopy
equivalences. Two facts are added.

* For every `K` and every vertex `k` of `K`, the comparison map followed by evaluation at `k` is
  precomposition with the leg of the cone at `k`, in `H`
  (`toKanHomotopyCategory_map_colimitMappingSpaceComposition_value`).
* For `K = N(A)` with `A` a set, the evaluations at the elements of `A` identify the space of
  morphisms from a diagram to a constant diagram with the product of the mapping spaces
  (`isIso_piLift_diagramMappingSpaceToConstantValue`).

`isCoproductDiagram_iff_isIso_coproductMappingSpaceComparison` is the same statement for the
comparison map out of the left mapping space `Hom^L(X, z)`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-! ### Evaluation of morphisms of diagrams at a vertex -/

/-- Evaluation at a vertex `k` sends the vertex of `Fun(K, C)` given by a diagram `g` to the value
of `g` at `k`. -/
private theorem const_functionSpaceVertexEquiv_comp_evalAtVertex (g : K ⟶ C) (k : K _⦋0⦌)
    (T : SSet.{u}) :
    (SSet.const (SSet.functionSpaceVertexEquiv K C g) : T ⟶ (ihom K).obj C) ≫ evalAtVertex k C =
      SSet.const (g.app (op ⦋0⦌) k) := by
  rw [comp_evalAtVertex, const_functionSpaceVertexEquiv_uncurry, lift_fst_assoc, SSet.const_comp]

/-- Evaluation at a vertex sends the vertex of `Fun(K, C)` given by the constant diagram at `z`
to `z`. -/
private theorem const_functionSpaceVertexEquiv_const_comp_evalAtVertex (z : C _⦋0⦌) (k : K _⦋0⦌)
    (T : SSet.{u}) :
    (SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const z)) : T ⟶ (ihom K).obj C) ≫
      evalAtVertex k C = SSet.const z := by
  rw [comp_evalAtVertex, const_functionSpaceVertexEquiv_uncurry, SSet.comp_const, SSet.comp_const]

/-- The value at a vertex `k` of `K` of a morphism from a diagram `p : K ⟶ C` to the constant
diagram at `z`, as a map from the space of such morphisms to the mapping space
`Map(p(k), z)`. -/
def diagramMappingSpaceToConstantValue (p : K ⟶ C) (z : C _⦋0⦌) (k : K _⦋0⦌) :
    diagramMappingSpaceToConstant p z ⟶ cylinderMappingFiber (p.app (op ⦋0⦌) k) z :=
  (cylinderMappingFiberHomEquiv _ _).symm
    ⟨(cylinderMappingFiberHomEquiv _ _ (𝟙 (diagramMappingSpaceToConstant p z))).val ≫
      evalAtVertex k C, by
        rw [← Category.assoc, (cylinderMappingFiberHomEquiv _ _ (𝟙 _)).property.1,
          const_functionSpaceVertexEquiv_comp_evalAtVertex], by
        rw [← Category.assoc, (cylinderMappingFiberHomEquiv _ _ (𝟙 _)).property.2,
          const_functionSpaceVertexEquiv_const_comp_evalAtVertex]⟩

/-- The value at `k` of a family of morphisms of diagrams is the evaluation at `k` of its
cylinder. -/
theorem diagramMappingSpaceToConstantValue_val (p : K ⟶ C) (z : C _⦋0⦌) (k : K _⦋0⦌)
    {T : SSet.{u}} (g : T ⟶ diagramMappingSpaceToConstant p z) :
    (cylinderMappingFiberHomEquiv _ _ (g ≫ diagramMappingSpaceToConstantValue p z k)).val =
      (cylinderMappingFiberHomEquiv _ _ g).val ≫ evalAtVertex k C := by
  rw [cylinderMappingFiberHomEquiv_naturality, diagramMappingSpaceToConstantValue,
    Equiv.apply_symm_apply, ← Category.assoc, ← cylinderMappingFiberHomEquiv_naturality,
    Category.comp_id]

/-! ### The legs of the comparison map of a cone -/

/-- The value at a vertex `k` of the transformation from the diagram of a cone to the constant
diagram at its cone point is the leg of the cone at `k`. -/
theorem colimitConeNaturalTransformation_comp_evalAtVertex
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (k : K _⦋0⦌) :
    colimitConeNaturalTransformation q ≫ evalAtVertex k C =
      SSet.yonedaEquiv.symm (colimitConeLeg q k).edge := by
  have h : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (lift (fst K Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1]) =
      lift (SSet.const k) (lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (cylinderReorder K (Δ[0] : SSet.{u})).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [cylinderReorder]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [cylinderReorder]
  rw [comp_evalAtVertex, colimitConeNaturalTransformation, uncurry_curry, coneEdgeShape,
    ← Category.assoc, ← Category.assoc, h, colimitConeLeg_edge, Equiv.symm_apply_apply,
    Category.assoc, Category.assoc, ← Category.assoc _ _ q, ← Category.assoc _ _ q,
    point_cylinderComparison]
  simp only [Category.assoc]

/-- Precomposition with an edge `e : x ⟶ a`, as a map of mapping spaces
`Map(a, z) ⟶ Map(x, z)`. -/
@[expose] def cylinderPrecomposition [C.Quasicategory] {x a : C _⦋0⦌} (e : C.Edge x a)
    (z : C _⦋0⦌) :
    cylinderMappingFiber a z ⟶ cylinderMappingFiber x z :=
  lift (edgeFamily _ e) (𝟙 _) ≫ cylinderPostcomposition x a z

/-- **The comparison map of a cone, evaluated at a vertex, is precomposition with the leg.** -/
theorem toKanHomotopyCategory_map_colimitMappingSpaceComposition_value [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (z : C _⦋0⦌) (k : K _⦋0⦌) :
    toKanHomotopyCategory.map (colimitMappingSpaceComposition q z ≫
        diagramMappingSpaceToConstantValue (colimitConeDiagram q) z k) =
      toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber (colimitConeApex q) z ≫
        cylinderPrecomposition (colimitConeLeg q k) z) := by
  let T := leftMappingSpace (colimitConeApex q) z
  obtain ⟨w, h₀, h₁, hs, hl⟩ := exists_colimitMappingSpaceCompositionWitness q z (𝟙 T)
  let s : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ ((Δ[1] : SSet.{u}) ⊗ T) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  let G : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ C :=
    s ≫ fatJoinCylinder Δ[1] T ≫ w ≫ evalAtVertex k C
  have hr (i : Fin 2) : leftCylinderEndpoint i (T ⊗ Δ[1]) ≫ s ≫ fatJoinCylinder Δ[1] T =
      (β_ T (Δ[1] : SSet.{u})).hom ≫ fatEdgeCylinder i T := by
    have h : leftCylinderEndpoint i (T ⊗ Δ[1]) ≫ s = (β_ T (Δ[1] : SSet.{u})).hom ≫
        lift (lift (SSet.const (endpointVertex i)) (snd Δ[1] T)) (fst Δ[1] T) := rfl
    rw [← Category.assoc, h, Category.assoc]
    rfl
  have h := cylinderPostcomposition_square G
    (edgeFamily T (colimitConeLeg q k))
    (leftMappingSpaceToCylinderFiber (colimitConeApex q) z)
    (colimitMappingSpaceComposition q z ≫
      diagramMappingSpaceToConstantValue (colimitConeDiagram q) z k)
    (constantCylinder T z) ?_ ?_ ?_ ?_
  · rw [cylinderPostcomposition_constant] at h
    rw [← h, cylinderPrecomposition, ← Category.assoc]
    congr 2
  · have hs' : Δ[1] ◁ SSet.ι₀ ≫ s = SSet.ι₀ := rfl
    rw [edgeFamily_val, ← Category.assoc, hs', ι₀_fatJoinCylinder_assoc, reassoc_of% h₀,
      colimitConeNaturalTransformation_comp_evalAtVertex]
  · rw [reassoc_of% (hr 1), reassoc_of% hs, comp_evalAtVertex, uncurry_curry, lift_snd_assoc,
      Category.id_comp, colimitConeApexMappingCylinder_eq, Category.id_comp, cylinderFamilyPrism]
  · rw [reassoc_of% (hr 0), reassoc_of% hl, cylinderFamilyPrism,
      diagramMappingSpaceToConstantValue_val]
  · have hs' : Δ[1] ◁ SSet.ι₁ ≫ s = SSet.ι₁ := rfl
    rw [← Category.assoc, hs', ι₁_fatJoinCylinder_assoc, reassoc_of% h₁,
      const_functionSpaceVertexEquiv_const_comp_evalAtVertex, SSet.comp_const, constantCylinder_val]

/-! ### Products of mapping spaces in the homotopy category of spaces -/

/-- Maps to a product of Kan complexes are equal in the homotopy category of spaces as soon as
their components are. -/
theorem toKanHomotopyCategory_map_piLift_congr {A : Type u} {T : SSet.{u}} {M : A → SSet.{u}}
    [∀ α, (M α).KanComplex] {f g : ∀ α, T ⟶ M α}
    (h : ∀ α, toKanHomotopyCategory.map (f α) = toKanHomotopyCategory.map (g α)) :
    toKanHomotopyCategory.map (Pi.lift f) = toKanHomotopyCategory.map (Pi.lift g) := by
  have := kanComplex_pi M inferInstance
  rw [toKanHomotopyCategory_map_eq_iff_homotopy]
  have H (α : A) : SSet.Homotopy (f α) (g α) :=
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 (h α)).some
  exact ⟨simplicialHomotopyOfCylinder (Pi.lift fun α ↦ (H α).h)
    (Pi.hom_ext _ _ fun α ↦ by
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]; exact (H α).h₀)
    (Pi.hom_ext _ _ fun α ↦ by
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]; exact (H α).h₁)⟩

/-! ### Morphisms from a discrete diagram to a constant diagram -/

section Discrete

variable {A : Type u}

/-- A map out of the product of a discrete nerve with a simplicial set is determined by its
restrictions to the vertices of the nerve. -/
private theorem discreteProduct_hom_ext {S : SSet.{u}} {F F' : nerve (Discrete A) ⊗ S ⟶ C}
    (h : ∀ α, lift (SSet.const (discreteVertex α)) (𝟙 S) ≫ F =
      lift (SSet.const (discreteVertex α)) (𝟙 S) ≫ F') : F = F' := by
  ext m ⟨k, x⟩
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (h (k.obj 0).as) m) x
  have hk := map_const_discreteVertex k
  have key (G : nerve (Discrete A) ⊗ S ⟶ C) :
      (lift (SSet.const (discreteVertex (k.obj 0).as)) (𝟙 _) ≫ G).app m x = G.app m (k, x) :=
    congrArg (G.app m) (Prod.ext hk rfl)
  exact (key _).symm.trans (h'.trans (key _))

/-- The map out of the product of a discrete nerve with a simplicial set given by a family of
maps. -/
private def discreteProductDesc {S : SSet.{u}} (F : A → (S ⟶ C)) :
    nerve (Discrete A) ⊗ S ⟶ C where
  app m := TypeCat.ofHom fun x ↦ (F (x.1.obj 0).as).app m x.2
  naturality {m m'} f := by
    ext x
    have h : (((nerve (Discrete A)).map f x.1).obj 0).as = (x.1.obj 0).as :=
      (Discrete.eq_of_hom (x.1.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).symm
    change (F (((nerve (Discrete A)).map f x.1).obj 0).as).app m' _ =
      C.map f ((F (x.1.obj 0).as).app m x.2)
    rw [h]
    exact ConcreteCategory.congr_hom ((F (x.1.obj 0).as).naturality f) x.2

private theorem lift_comp_discreteProductDesc {S : SSet.{u}} (F : A → (S ⟶ C)) (α : A) :
    lift (SSet.const (discreteVertex α)) (𝟙 S) ≫ discreteProductDesc F = F α := by
  ext m x
  rfl

/-- **Morphisms from a discrete diagram to a constant diagram are families of morphisms.** For a
family of objects `p` indexed by a set `A`, the values at the elements of `A` identify the space
of morphisms from `p` to the constant diagram at `z` with the product of the mapping spaces
`Map(p(α), z)`. -/
theorem isIso_piLift_diagramMappingSpaceToConstantValue (p : nerve (Discrete A) ⟶ C)
    (z : C _⦋0⦌) :
    IsIso (Pi.lift fun α : A ↦ diagramMappingSpaceToConstantValue p z (discreteVertex α)) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ⟨fun g g' h ↦ ?_, fun h ↦ ?_⟩
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    apply uncurry_injective
    apply discreteProduct_hom_ext
    intro α
    have hα := congrArg (fun k ↦ (cylinderMappingFiberHomEquiv _ _ (k ≫ Pi.π _ α)).val) h
    simp only [Category.assoc, Pi.lift_comp_π, diagramMappingSpaceToConstantValue_val,
      comp_evalAtVertex] at hα
    exact hα
  · let F (α : A) : (Δ[1] : SSet.{u}) ⊗ T ⟶ C :=
      (cylinderMappingFiberHomEquiv _ _ (h ≫ Pi.π _ α)).val
    have hF (i : Fin 2) (g : nerve (Discrete A) ⟶ C)
        (hg : ∀ α, leftCylinderEndpoint i T ≫ F α = SSet.const (discreteVertex α) ≫ g) :
        leftCylinderEndpoint i T ≫ curry (discreteProductDesc F) =
          SSet.const (SSet.functionSpaceVertexEquiv _ C g) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, const_functionSpaceVertexEquiv_uncurry]
      apply discreteProduct_hom_ext
      intro α
      rw [← Category.assoc, lift_whiskerLeft, Category.id_comp, lift_fst_assoc,
        ← hg α, ← lift_comp_discreteProductDesc F α, ← Category.assoc]
      congr 1
    let g : T ⟶ diagramMappingSpaceToConstant p z :=
      (cylinderMappingFiberHomEquiv _ _).symm ⟨curry (discreteProductDesc F),
        hF 0 p fun α ↦ (cylinderMappingFiberHomEquiv _ _ (h ≫ Pi.π _ α)).property.1.trans
          (SSet.const_comp _ _).symm,
        hF 1 (SSet.const z) fun α ↦
          (cylinderMappingFiberHomEquiv _ _ (h ≫ Pi.π _ α)).property.2.trans
            (SSet.comp_const _ _).symm⟩
    refine ⟨g, Pi.hom_ext _ _ fun α ↦ ?_⟩
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    simp only [Category.assoc, Pi.lift_comp_π]
    rw [diagramMappingSpaceToConstantValue_val, Equiv.apply_symm_apply, comp_evalAtVertex,
      uncurry_curry, lift_comp_discreteProductDesc]

/-! ### Coproducts -/

/-- The comparison map of a cone over a family of objects `{X_α}` with cone point `X`, as a map
from the mapping space out of `X` to the product of the mapping spaces out of the `X_α`. -/
def coproductMappingSpaceComparison [C.Quasicategory]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) (z : C _⦋0⦌) :
    leftMappingSpace (colimitConeApex q) z ⟶
      ∏ᶜ fun α : A ↦
        cylinderMappingFiber ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex α)) z :=
  Pi.lift fun α ↦ colimitMappingSpaceComposition q z ≫
    diagramMappingSpaceToConstantValue (colimitConeDiagram q) z (discreteVertex α)

/-- The components of the comparison map of a cone over a family of objects are the
precompositions with the legs of the cone. -/
theorem toKanHomotopyCategory_map_coproductMappingSpaceComparison_π [C.Quasicategory]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) (z : C _⦋0⦌) (α : A) :
    toKanHomotopyCategory.map (coproductMappingSpaceComparison q z ≫ Pi.π _ α) =
      toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber (colimitConeApex q) z ≫
        cylinderPrecomposition (colimitConeLeg q (discreteVertex α)) z) := by
  rw [coproductMappingSpaceComparison, Pi.lift_comp_π]
  exact toKanHomotopyCategory_map_colimitMappingSpaceComposition_value q z _

/-- A cone over a family of objects is a coproduct diagram if and only if its comparison maps to
the products of mapping spaces are isomorphisms in the homotopy category of spaces. -/
theorem isCoproductDiagram_iff_isIso_coproductMappingSpaceComparison [C.Quasicategory]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) :
    IsCoproductDiagram q ↔ ∀ z : C _⦋0⦌,
      IsIso (toKanHomotopyCategory.map (coproductMappingSpaceComparison q z)) := by
  rw [IsCoproductDiagram,
    isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition]
  refine forall_congr' fun z ↦ ?_
  have : (leftMappingSpace (colimitConeApex q) z).KanComplex := leftMappingSpace_kanComplex _ _
  have : ((ihom (nerve (Discrete A))).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have : (diagramMappingSpaceToConstant (colimitConeDiagram q) z).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have := isIso_piLift_diagramMappingSpaceToConstantValue (colimitConeDiagram q) z
  have h : coproductMappingSpaceComparison q z = colimitMappingSpaceComposition q z ≫
      Pi.lift fun α : A ↦
        diagramMappingSpaceToConstantValue (colimitConeDiagram q) z (discreteVertex α) :=
    Pi.hom_ext _ _ fun α ↦ by
      rw [coproductMappingSpaceComparison, Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π]
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, h, Functor.map_comp, isIso_comp_right_iff]

/-- **HTT §4.4.1, mapping space characterization of coproducts.** Let `q` be a cone over a family
of objects `{X_α}` of an ∞-category `C`, with cone point `X` and legs `φ_α : X_α ⟶ X`. Then
`q` is a coproduct diagram if and only if, for every object `z`, precomposition with the legs is an
isomorphism `Map(X, z) ⟶ ∏_α Map(X_α, z)` in the homotopy category of spaces. -/
theorem isCoproductDiagram_iff_isIso_cylinderPrecomposition [C.Quasicategory]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) :
    IsCoproductDiagram q ↔ ∀ z : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (Pi.lift fun α : A ↦
        cylinderPrecomposition (colimitConeLeg q (discreteVertex α)) z)) := by
  rw [isCoproductDiagram_iff_isIso_coproductMappingSpaceComparison]
  refine forall_congr' fun z ↦ ?_
  have (α : A) : (cylinderMappingFiber
      ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex α)) z).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have := leftMappingSpace_kanComplex (colimitConeApex q) z
  have := cylinderMappingFiber_kanComplex (colimitConeApex q) z
  have : IsIso (toKanHomotopyCategory.map
      (leftMappingSpaceToCylinderFiber (colimitConeApex q) z)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
  have h : toKanHomotopyCategory.map (coproductMappingSpaceComparison q z) =
      toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber (colimitConeApex q) z) ≫
        toKanHomotopyCategory.map (Pi.lift fun α : A ↦
          cylinderPrecomposition (colimitConeLeg q (discreteVertex α)) z) := by
    rw [← Functor.map_comp]
    have h' : leftMappingSpaceToCylinderFiber (colimitConeApex q) z ≫ (Pi.lift fun α : A ↦
        cylinderPrecomposition (colimitConeLeg q (discreteVertex α)) z) =
        Pi.lift fun α : A ↦ leftMappingSpaceToCylinderFiber (colimitConeApex q) z ≫
          cylinderPrecomposition (colimitConeLeg q (discreteVertex α)) z :=
      Pi.hom_ext _ _ fun α ↦ by rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    rw [h']
    exact toKanHomotopyCategory_map_piLift_congr fun α ↦
      toKanHomotopyCategory_map_colimitMappingSpaceComposition_value q z _
  rw [h, isIso_comp_left_iff]

end Discrete

end

end HigherToposTheory
