module

public import HigherToposTheory.Chapter4.WeakExponentialLimit
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# A diagram-independent model presentation for HTT Proposition A.3.6.15

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. The printed proof first replaces the combinatorial model
category by a Quillen equivalent simplicial one (Dugger), and then reads the
homotopy (co)limits in the underlying quasicategory (Theorem 4.2.4.1 and
Proposition A.3.3.12).

`ModelConeTransfer d r` asks for this transfer only for the two cones of the
given input `d`. Here `ModelPresentation r` asks for it once for the
realization `r`, for every poset in the index universe and every diagram on it.
It concerns only the two cone shapes of the printed statement: the greatest
element of a poset, covariantly and contravariantly. The main theorem below
is `isHomotopyLimit_of_coherentPresentation` with this presentation in place
of the transfer of the particular input.

`ModelPresentation.of_tests` obtains the presentation from tests on `r` alone,
the form in which Theorem 4.2.4.1 and Proposition A.3.3.12 read model homotopy
(co)limits: `r` sends weak equivalences to equivalences; it sends a cocone on a
projectively cofibrant diagram whose colimit comparison is a weak equivalence
to a colimit diagram; a cone on an injectively fibrant diagram that it sends to
a limit diagram has limit comparison a weak equivalence; and injectively
fibrant replacements exist. The printed cone and its replacement differ by a
transformation of ordinary cone diagrams whose components are weak
equivalences, so their realizations are equivalent in the function
quasicategory (`functionSpaceIsoClass_nerveCoconeDiagram_eq`,
`functionSpaceIsoClass_oppositeCoconeDiagram_eq`), and (co)limit diagrams are
invariant under that equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u v w b s t

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

section Transport

/-! ### Equivalent realized cocones

A transformation of ordinary cocone diagrams whose components are sent to
equivalences gives equivalent realized cocones, in either variance. These are
the comparisons between a printed cone and its cofibrant or fibrant
replacement. -/

variable {E' E : Type t} [SmallCategory E'] [SmallCategory E]

set_option backward.isDefEq.respectTransparency false in
/-- The vertex edge of the cylinder of a natural transformation is its component. -/
theorem cylinderEdge_nerveNatTransCylinder {G G' : E' ⥤ E} (α : G ⟶ G')
    (a : (nerve E') _⦋0⦌) :
    cylinderEdge (nerveNatTransCylinder α) a = ComposableArrows.mk₁ (α.app (a.obj 0)) := by
  have key : ∀ f : (0 : Fin 1) ⟶ 0, G.map (a.map f) ≫ α.app (a.obj 0) = α.app (a.obj 0) := by
    intro f
    rw [Subsingleton.elim f (𝟙 _), a.map_id, G.map_id, Category.id_comp]
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key _

/-- A natural transformation whose components are sent to equivalences identifies
the two composites in the isomorphism classes of the function quasicategory. -/
theorem functionSpaceIsoClass_nerveMap_eq_of_natTrans {D : SSet.{t}} [D.Quasicategory]
    {G G' : E' ⥤ E} (α : G ⟶ G') (s : nerve E ⟶ D)
    (hα : ∀ x, IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app x)))))) :
    functionSpaceIsoClass (nerveMap G ≫ s) = functionSpaceIsoClass (nerveMap G' ≫ s) := by
  have h := functionSpaceIsoClass_eq_of_cylinder (nerveNatTransCylinder α ≫ s) fun a ↦ by
    rw [cylinderEdge_comp, cylinderEdge_nerveNatTransCylinder]
    exact (isIso_homMk_iff_nonempty_invStruct _).1 (hα _)
  rwa [← Category.assoc, ι₀_nerveNatTransCylinder, ← Category.assoc,
    ι₁_nerveNatTransCylinder] at h

/-- Precomposition respects equality of function-space isomorphism classes. -/
theorem functionSpaceIsoClass_comp_eq {A B D : SSet.{t}} (f : A ⟶ B) {g g' : B ⟶ D}
    (h : functionSpaceIsoClass g = functionSpaceIsoClass g') :
    functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass (f ≫ g') := by
  rw [← pre_functionSpaceIsoClass, h, pre_functionSpaceIsoClass]

/-- The colimit property is invariant under equivalence of the full cocones. -/
theorem isColimitDiagram_of_functionSpaceIsoClass_eq {K D : SSet.{t}} [D.Quasicategory]
    {p q : simplicialJoin K (Δ[0] : SSet.{t}) ⟶ D}
    (h : functionSpaceIsoClass p = functionSpaceIsoClass q) (hp : IsColimitDiagram p) :
    IsColimitDiagram q := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from D) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  exact (isRelativeColimitDiagram_stdSimplexZero_iff q).1
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq _ h).1
      ((isRelativeColimitDiagram_stdSimplexZero_iff p).2 hp))

/-- Nerve maps compose. -/
theorem nerveMap_comp_nerveMap {E'' : Type t} [SmallCategory E''] (F : E'' ⥤ E') (G : E' ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext d x
  rfl

/-- The opposite comparison of nerves is natural, in the inverse direction. -/
@[reassoc]
theorem opFunctor_map_nerveMap_comp_nerveOpIso_inv (F : E' ⥤ E) :
    opFunctor.map (nerveMap F) ≫ (nerveOpIso E).inv = (nerveOpIso E').inv ≫ nerveMap F.op := by
  rw [Iso.eq_inv_comp, ← nerveMap_op_comp_nerveOpIso_hom_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A contravariant nerve map, read on the opposite of the nerve. -/
theorem nerveOpIso_inv_comp_nerveMap (W : E'ᵒᵖ ⥤ E) :
    (nerveOpIso E').inv ≫ nerveMap W =
      opFunctor.map (nerveMap W.rightOp) ≫ (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) := by
  rw [opFunctor_map_nerveMap_comp_nerveOpIso_inv_assoc, nerveMap_comp_nerveMap]
  rfl

/-- The right cone on an ordinary nerve, charted by the nerve of the
categorical join with a point. -/
def coconeChart (I : Type t) [SmallCategory I] :
    simplicialJoin (nerve I) (Δ[0] : SSet.{t}) ⟶ nerve (I ⋆ ULift.{t} (Fin 1)) :=
  simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{t} 0).hom) ≫
    (nerveJoinIso I (ULift.{t} (Fin 1))).inv

/-- The same chart in opposite variance. -/
def coconeChartOp (I : Type t) [SmallCategory I] :
    simplicialJoin (Δ[0] : SSet.{t}) (nerve I).op ⟶ nerve (I ⋆ ULift.{t} (Fin 1))ᵒᵖ :=
  oppositeCoconeDiagram (coconeChart I) ≫ (nerveOpIso (I ⋆ ULift.{t} (Fin 1))).inv

/-- An ordinary cocone diagram is the nerve of the corresponding functor on the
categorical join, read through the chart. -/
theorem nerveCoconeDiagram_eq_coconeChart {I : Type t} [SmallCategory I] {F : I ⥤ E}
    (c : Cocone F) :
    nerveCoconeDiagram c = coconeChart I ≫
      nerveMap (coconeJoinExtension ((Functor.const (ULift.{t} (Fin 1))).obj c)) := by
  have h : simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{t} 0).inv) ≫
      nerveCoconeDiagram c = (nerveJoinIso I (ULift.{t} (Fin 1))).inv ≫
        nerveMap (coconeJoinExtension ((Functor.const (ULift.{t} (Fin 1))).obj c)) :=
    nerveCoconeDiagram_on_join c
  have e : (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{t} 0).hom) ≫
      (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve.{t} 0).inv) = 𝟙 _ := by
    simp
  rw [coconeChart, Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, e,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The opposite of an ordinary cocone diagram, read in the original category,
through the opposite chart. -/
@[reassoc]
theorem oppositeCoconeDiagram_eq_coconeChartOp {I : Type t} [SmallCategory I] {F : I ⥤ Eᵒᵖ}
    (c : Cocone F) :
    oppositeCoconeDiagram (nerveCoconeDiagram c) ≫ (nerveOpIso Eᵒᵖ).inv ≫
        nerveMap (unopUnop E) = coconeChartOp I ≫
      nerveMap ((coconeJoinExtension ((Functor.const (ULift.{t} (Fin 1))).obj c)).op ⋙
        unopUnop E) := by
  rw [nerveCoconeDiagram_eq_coconeChart, oppositeCoconeDiagram_postcomp, Category.assoc,
    opFunctor_map_nerveMap_comp_nerveOpIso_inv_assoc, ← nerveMap_comp_nerveMap, coconeChartOp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing an ordinary cocone diagram with a nerve map is the nerve
diagram of the image cocone. -/
theorem nerveCoconeDiagram_comp_nerveMap {I : Type t} [SmallCategory I] {F : I ⥤ E'}
    (c : Cocone F) (K : E' ⥤ E) :
    nerveCoconeDiagram c ≫ nerveMap K = nerveCoconeDiagram (K.mapCocone c) := by
  rw [nerveCoconeDiagram_eq_coconeChart, nerveCoconeDiagram_eq_coconeChart, Category.assoc,
    nerveMap_comp_nerveMap]
  congr 2
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
  cases f with
  | left x y f =>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | right x y f =>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact K.map_id c.pt
  | edge i b =>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The transformation of join extensions given by a transformation of diagrams
and a compatible map of apexes. -/
def coconeJoinExtensionMap {I : Type t} [SmallCategory I] {F F' : I ⥤ E} {c : Cocone F}
    {c' : Cocone F'} (β : F ⟶ F') (φ : c.pt ⟶ c'.pt)
    (w : ∀ i, c.ι.app i ≫ φ = β.app i ≫ c'.ι.app i) :
    coconeJoinExtension ((Functor.const (ULift.{t} (Fin 1))).obj c) ⟶
      coconeJoinExtension ((Functor.const (ULift.{t} (Fin 1))).obj c') :=
  Join.mkNatTrans β
    { app := fun _ ↦ φ
      naturality := by
        intro _ _ _
        change 𝟙 _ ≫ φ = φ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id] }
    (by
      ext ⟨i, b⟩
      exact w i)

/-- Cocone diagrams related by a transformation of diagrams and a compatible
map of apexes, all sent to equivalences, are equivalent after realization. -/
theorem functionSpaceIsoClass_nerveCoconeDiagram_eq {D : SSet.{t}} [D.Quasicategory]
    {I : Type t} [SmallCategory I] {F F' : I ⥤ E} {c : Cocone F} {c' : Cocone F'}
    (β : F ⟶ F') (φ : c.pt ⟶ c'.pt) (w : ∀ i, c.ι.app i ≫ φ = β.app i ≫ c'.ι.app i)
    (s : nerve E ⟶ D)
    (hβ : ∀ i, IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ (β.app i))))))
    (hφ : IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))))) :
    functionSpaceIsoClass (nerveCoconeDiagram c ≫ s) =
      functionSpaceIsoClass (nerveCoconeDiagram c' ≫ s) := by
  rw [nerveCoconeDiagram_eq_coconeChart, nerveCoconeDiagram_eq_coconeChart, Category.assoc,
    Category.assoc]
  refine functionSpaceIsoClass_comp_eq _
    (functionSpaceIsoClass_nerveMap_eq_of_natTrans (coconeJoinExtensionMap β φ w) s ?_)
  rintro (i | b)
  · exact hβ i
  · exact hφ

/-- The opposite variance: cocone diagrams in `Eᵒᵖ`, related as above, give
equivalent opposite cones in the realization of `E`. -/
theorem functionSpaceIsoClass_oppositeCoconeDiagram_eq {D : SSet.{t}} [D.Quasicategory]
    {I : Type t} [SmallCategory I] {F F' : I ⥤ Eᵒᵖ} {c : Cocone F} {c' : Cocone F'}
    (β : F ⟶ F') (φ : c.pt ⟶ c'.pt) (w : ∀ i, c.ι.app i ≫ φ = β.app i ≫ c'.ι.app i)
    (s : nerve E ⟶ D)
    (hβ : ∀ i, IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ (β.app i).unop)))))
    (hφ : IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.unop))))) :
    functionSpaceIsoClass (oppositeCoconeDiagram (nerveCoconeDiagram c) ≫
        (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) ≫ s) =
      functionSpaceIsoClass (oppositeCoconeDiagram (nerveCoconeDiagram c') ≫
        (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) ≫ s) := by
  rw [oppositeCoconeDiagram_eq_coconeChartOp_assoc, oppositeCoconeDiagram_eq_coconeChartOp_assoc]
  refine (functionSpaceIsoClass_comp_eq _ (functionSpaceIsoClass_nerveMap_eq_of_natTrans
    (Functor.whiskerRight (NatTrans.op (coconeJoinExtensionMap β φ w)) (unopUnop E)) s ?_)).symm
  rintro ⟨i | b⟩
  · exact hβ i
  · exact hφ

/-- The limit property transported between equivalent opposite cones. -/
theorem isLimitDiagram_of_oppositeCoconeDiagram {D : SSet.{t}} [D.Quasicategory]
    {I : Type t} [SmallCategory I] {F F' : I ⥤ Eᵒᵖ} {c : Cocone F} {c' : Cocone F'}
    (β : F ⟶ F') (φ : c.pt ⟶ c'.pt) (w : ∀ i, c.ι.app i ≫ φ = β.app i ≫ c'.ι.app i)
    (s : nerve E ⟶ D)
    (hβ : ∀ i, IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ (β.app i).unop)))))
    (hφ : IsIso (homMk (Edge.mk' (s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.unop)))))
    (h : IsLimitDiagram (oppositeCoconeDiagram (nerveCoconeDiagram c') ≫
        (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) ≫ s)) :
    IsLimitDiagram (oppositeCoconeDiagram (nerveCoconeDiagram c) ≫
        (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) ≫ s) :=
  (isLimitDiagram_iff_of_coneEquivalence _ _
    (functionSpaceIsoClass_oppositeCoconeDiagram_eq β φ w s hβ hφ)).2 h

end Transport


variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]

set_option backward.isDefEq.respectTransparency false in
/-- The cocone of a covariant poset diagram at the greatest element. -/
@[expose] def topCocone [OrderTop A] (Y : A ⥤ M) : Cocone (belowTopInclusion ⋙ Y) where
  pt := Y.obj ⊤
  ι :=
    { app := fun a ↦ Y.map (homOfLE (le_top : a.val ≤ ⊤))
      naturality := by
        intro a a' f
        let i : a.val ⟶ a'.val := homOfLE (leOfHom f)
        let j : a'.val ⟶ (⊤ : A) := homOfLE le_top
        let k : a.val ⟶ (⊤ : A) := homOfLE le_top
        change Y.map i ≫ Y.map j = Y.map k ≫ 𝟙 _
        exact (Y.map_comp i j).symm.trans
          ((congrArg Y.map (Subsingleton.elim (i ≫ j) k)).trans (Category.comp_id _).symm) }

set_option backward.isDefEq.respectTransparency false in
/-- The cone of a contravariant poset diagram at the greatest element. -/
@[expose] def topCone [OrderTop A] (Z : Aᵒᵖ ⥤ M) : Cone (belowTopInclusion.op ⋙ Z) where
  pt := Z.obj (op ⊤)
  π :=
    { app := fun a ↦ Z.map ((homOfLE (le_top : a.unop.val ≤ ⊤)).op)
      naturality := by
        intro a a' f
        let i : op a.unop.val ⟶ op a'.unop.val := (homOfLE (leOfHom f.unop)).op
        let j : op (⊤ : A) ⟶ op a.unop.val := (homOfLE le_top).op
        let k : op (⊤ : A) ⟶ op a'.unop.val := (homOfLE le_top).op
        change 𝟙 _ ≫ Z.map k = Z.map j ≫ Z.map i
        exact (Category.id_comp _).trans
          ((congrArg Z.map (Subsingleton.elim k (j ≫ i))).trans (Z.map_comp j i)) }

/-- The cocone of the model input is the top cocone of its covariant diagram. -/
theorem ModelDiagram.yCocone_eq_topCocone [OrderTop A] (d : ModelDiagram A M) :
    d.yCocone = topCocone d.Y := by
  rfl

/-- The cone of the model input is the top cone of its contravariant diagram. -/
theorem ModelDiagram.zCone_eq_topCone [OrderTop A] (d : ModelDiagram A M) :
    d.zCone = topCone d.Z := by
  rfl

/-- The opposite cocone diagram, through `Aᵒᵖ ⥤ A`, read in the original category. -/
theorem oppositeCoconeDiagram_comp_nerveMap {I I' : Type t} [SmallCategory I] [SmallCategory I']
    {E : Type t} [SmallCategory E] {F : I ⥤ I'} (c : Cocone F) (W : I'ᵒᵖ ⥤ E) :
    (oppositeCoconeDiagram (nerveCoconeDiagram c) ≫ (nerveOpIso I').inv) ≫ nerveMap W =
      oppositeCoconeDiagram (nerveCoconeDiagram (W.rightOp.mapCocone c)) ≫
        (nerveOpIso Eᵒᵖ).inv ≫ nerveMap (unopUnop E) := by
  rw [Category.assoc, nerveOpIso_inv_comp_nerveMap, ← oppositeCoconeDiagram_postcomp_assoc,
    nerveCoconeDiagram_comp_nerveMap]

/-- A strict model cone in the supplied realization: the opposite of the
nerve cocone of the opposite cone, read in the original category. -/
def realizeCone {J : Type (max v w b)} [SmallCategory J] {G : Jᵒᵖ ⥤ M} (c : Cone G)
    {D : SSet.{max v w b}} (r : ModelNerve.{v,w,b} M ⟶ D) :
    simplicialJoin (Δ[0] : SSet.{max v w b}) (nerve J).op ⟶ D :=
  oppositeCoconeDiagram (nerveCoconeDiagram (coconeRightOpOfCone (AsSmall.up.mapCone c))) ≫
    (nerveOpIso (AsSmall.{max v w b} M)ᵒᵖ).inv ≫ nerveMap (unopUnop (AsSmall.{max v w b} M)) ≫ r

/-- The realized cone has the realized diagram as its base. -/
theorem realizeCone_inr {J : Type (max v w b)} [SmallCategory J] {G : Jᵒᵖ ⥤ M} (c : Cone G)
    {D : SSet.{max v w b}} (r : ModelNerve.{v,w,b} M ⟶ D) :
    simplicialJoinInr (Δ[0] : SSet.{max v w b}) (nerve J).op ≫ realizeCone.{v,w,b} c r =
      (nerveOpIso J).inv ≫ realizeFunctor.{v,w,b} G r := by
  rw [realizeCone, oppositeCoconeDiagram_restrict_assoc, nerveCoconeDiagram_inl, realizeFunctor,
    ← Category.assoc (nerveOpIso J).inv, nerveOpIso_inv_comp_nerveMap]
  simp only [Category.assoc]

variable [ModelCategory M] {C : SSet.{max u v w b}}

/-- A realization `r` of the model category presents its homotopy colimits and
limits for the two cone shapes of A.3.6.15, for every poset with a greatest
element in the index universe and every diagram on it. -/
structure ModelPresentation (r : ModelNerve.{v,w,max u b} M ⟶ C) : Prop where
  preserves : ∀ (A : Type u) [PartialOrder A] [OrderTop A] [HasColimitsOfShape (BelowTop A) M]
    (Y : A ⥤ M), ModelIsHomotopyColimit (topCocone Y) →
      IsColimitDiagram (topChart.{u,max v w b} ≫ realizeFunctor.{v,w,max u b} (lower ⋙ Y) r)
  reflects : ∀ (A : Type u) [PartialOrder A] [OrderTop A] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    (Z : Aᵒᵖ ⥤ M),
      IsLimitDiagram (topChartOp.{u,max v w b} ≫ realizeFunctor.{v,w,max u b} (lower.op ⋙ Z) r) →
        IsHomotopyLimit (topCone Z)

variable {r : ModelNerve.{v,w,max u b} M ⟶ C}

/-- A presentation gives the cone transfer of every model input. -/
theorem ModelPresentation.transfer (P : ModelPresentation.{u,v,w,b} r) (d : ModelDiagram A M)
    [OrderTop A] [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    [IsLocallyPresentable.{s} M] :
    ModelConeTransfer.{u,v,w,b} d r where
  preserves h := P.preserves A d.Y h
  reflects h := P.reflects A d.Z h

set_option backward.isDefEq.respectTransparency false in
/-- The diagram-independent presentation follows from tests on the realization
alone: weak equivalences go to equivalences; on projectively cofibrant poset
diagrams, a cocone whose comparison from the colimit is a weak equivalence goes
to a colimit diagram; on injectively fibrant poset diagrams, a cone going to a
limit diagram has comparison into the limit a weak equivalence; and injectively
fibrant replacements exist. The proof compares the printed cone with its
replacement inside the function quasicategory. -/
theorem ModelPresentation.of_tests [C.Quasicategory]
    (inverts : ∀ ⦃x y : M⦄ (f : x ⟶ y), WeakEquivalence f →
      IsIso (homMk (Edge.mk' (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))))
    (colimit : ∀ (J : Type u) [PartialOrder J] [HasColimitsOfShape J M] (F : J ⥤ M)
      (c : Cocone F), ProjectivelyCofibrant F → WeakEquivalence (colimit.desc F c) →
        IsColimitDiagram (realizeCocone.{v,w,max u b} (c.whisker lower.{u,max v w b}) r))
    (limit : ∀ (J : Type u) [PartialOrder J] [HasLimitsOfShape Jᵒᵖ M] (G : Jᵒᵖ ⥤ M)
      (c : Cone G), IsInjectivelyFibrant G →
        IsLimitDiagram (realizeCone.{v,w,max u b} (c.whisker (Functor.op lower.{u,max v w b})) r) →
          WeakEquivalence (limit.lift G c))
    (replacement : ∀ (J : Type u) [PartialOrder J] (G : Jᵒᵖ ⥤ M),
      Nonempty (InjectiveFibrantReplacement G)) :
    ModelPresentation.{u,v,w,b} r where
  preserves A _ _ _ Y h := by
    obtain ⟨R, ρ, hcof, hρ, hdesc⟩ := h
    have hc := colimit (BelowTop A) R _ hcof hdesc
    rw [realizeCocone] at hc
    dsimp only [topChart]
    rw [realizeFunctor, ← Category.assoc, nerveCoconeDiagram_comp_nerveMap]
    refine isColimitDiagram_of_functionSpaceIsoClass_eq
      (functionSpaceIsoClass_nerveCoconeDiagram_eq
        (Functor.whiskerRight (Functor.whiskerLeft lower ρ) AsSmall.up.{w,v,max u v w b}) (𝟙 _)
        (fun i ↦ ?_) r (fun i ↦ inverts _ ((weakEquivalence_iff _).2 (hρ _))) ?_) hc
    · exact (Category.comp_id _).trans
        (CategoryTheory.Functor.map_comp AsSmall.up.{w,v,max u v w b} _ _)
    · exact inverts (𝟙 (Y.obj ⊤)) inferInstance
  reflects A _ _ _ Z h := by
    obtain ⟨R⟩ := replacement (BelowTop A) (belowTopInclusion.op ⋙ Z)
    refine ⟨R, limit (BelowTop A) R.diagram ((Cone.postcompose R.hom).obj (topCone Z)) R.fibrant
      ?_⟩
    dsimp only [topChartOp, topChart] at h
    rw [realizeFunctor, ← Category.assoc, oppositeCoconeDiagram_comp_nerveMap] at h
    simp only [Category.assoc] at h
    rw [realizeCone]
    refine isLimitDiagram_of_oppositeCoconeDiagram
      (NatTrans.rightOp (Functor.whiskerRight (Functor.whiskerLeft (Functor.op lower) R.hom)
        AsSmall.up.{w,v,max u v w b})) (𝟙 _) (fun i ↦ ?_) r
      (fun i ↦ inverts _ ((weakEquivalence_iff _).2 (R.weakEquivalence _))) ?_ h
    · exact (Category.comp_id _).trans (congrArg Quiver.Hom.op
        (CategoryTheory.Functor.map_comp AsSmall.up.{w,v,max u v w b} _ _))
    · exact inverts (𝟙 (Z.obj (op ⊤))) inferInstance

variable (d : ModelDiagram A M) (r)

set_option quotPrecheck false

set_option hygiene false in
local notation "I" => Raised.{u,max v w b} A
local notation "B" => nerve (Index I)
local notation "K" => nerve Iᵒᵖ
set_option hygiene false in
local notation "Z" => ModelDiagram.realizedZ.{u,v,w,b} d r
set_option hygiene false in
local notation "X" => ModelDiagram.realizedX.{u,v,w,b} d r

variable [OrderTop A] [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
  [IsLocallyPresentable.{s} M]

/-- **HTT Proposition A.3.6.15**, conditional on a diagram-independent model
presentation `r` and on the stated coherent providers. The conclusion concerns
the literal original model cone of `Z`. -/
theorem isHomotopyLimit_of_modelPresentation [C.Quasicategory]
    (H : ModelHypotheses.{u,v,w,s} d) (P : ModelPresentation.{u,v,w,b} r)
    (mul : C ⊗ C ⟶ C) (p : ProductComparison.{u,v,w,b} d r mul)
    (pointwise : (∀ a, PresentsHomotopyProduct (d.fst.app a) (d.snd.app a)) →
      ∀ a : B _⦋0⦌, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation B C a))))
    (F : ProductAdjointFamily mul)
    (adj : (∀ y : M, IsFibrant y → MultiplicationPreservesHomotopyColimits.{s,w,v} y) →
      IsQuasicategoryLeftAdjoint
        (opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map (F.exponential X))
        (F.exponential X))
    (mate : EndMate
      ((twistedIndexIso I).hom ≫ ModelDiagram.productDiagram.{u,v,w,b} d r mul)
      (twistedArrowSource K ≫ Z) (SSet.const (opObjEquiv.symm X))
      (twistedArrowTarget K ≫
        opFunctor.map (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (F.exponential X))))
    (read : EndReadback Z (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (F.exponential X)))
    (diagonal : (∀ a : A, ModelWeakExponential
      (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a))) →
        DiagonalEquivalences (p.matePoint (pointwise H.product) (F.exponential X) mate)) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_of_coherentPresentation d r H (P.transfer d) mul p pointwise F adj mate read
    diagonal

end

end HigherToposTheory.WeakExponentialLimit
