module

public import HigherToposTheory.Chapter6.GroupoidObjectCriteria
public import HigherToposTheory.Chapter6.SimplexFaceDiagrams
public import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import Mathlib.Tactic.TFAE
import HigherToposTheory.Chapter4.PushoutPasting
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# The actual pullback square of a simplicial object

The base of the coherent square is the ordinary walking cospan of the two
faces and their common vertex. Its apex is the whole standard simplex.
The corner of every such square is the value at `[0]`
(`faceSquareDiagram_corner`), and the nerve of the walking cospan is a
finite simplicial set (`finite_nerve_faceCospan`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (simplicialJoin simplicialJoinInr simplicialJoinBifunctor simplicialJoinInr_naturality
   nerveJoinIso nerveJoinIso_inr)

universe u

namespace HigherToposTheory.SimplicialObjectRestriction

noncomputable section

/-- The small ordinary walking cospan indexing the two faces and their
common vertex. -/
abbrev FaceCospan := AsSmall.{u} WalkingCospan

private abbrev Point := ULift.{u} (Fin 1)

private abbrev FaceSquare := Join Point.{u} FaceCospan.{u}

private abbrev cospanLeft : FaceCospan.{u}ᵒᵖ := op ((AsSmall.up).obj WalkingCospan.left)
private abbrev cospanRight : FaceCospan.{u}ᵒᵖ := op ((AsSmall.up).obj WalkingCospan.right)
private abbrev cospanCenter : FaceCospan.{u}ᵒᵖ := op ((AsSmall.up).obj WalkingCospan.one)

private instance : Quiver.IsThin FaceCospan.{u} :=
  fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))

private instance : Quiver.IsThin FaceSquare.{u} := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

private def faceLabel {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (x : WalkingCospan) : Finset (Fin (n + 1)) :=
  match x with
  | .some .left => S
  | .some .right => T
  | .none => {s}

private theorem faceLabel_subset {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) {x y : WalkingCospan} (a : x ⟶ y) :
    faceLabel S T s y ⊆ faceLabel S T s x := by
  change WidePullbackShape.Hom x y at a
  cases a with
  | id _ => exact Finset.Subset.rfl
  | term p =>
    cases p
    · exact Finset.singleton_subset_iff.2 hs
    · exact Finset.singleton_subset_iff.2 ht

private abbrev cospanLabel {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (x : FaceCospan.{u}ᵒᵖ) : Finset (Fin (n + 1)) :=
  faceLabel S T s ((AsSmall.down).obj x.unop)

private theorem cospanLabel_subset {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) {x y : FaceCospan.{u}ᵒᵖ} (f : x ⟶ y) :
    cospanLabel S T s x ⊆ cospanLabel S T s y :=
  faceLabel_subset S T s hs ht ((AsSmall.down).map f.unop)

private theorem cospanCases (v : FaceCospan.{u}ᵒᵖ) :
    v = cospanCenter ∨ v = cospanLeft ∨ v = cospanRight := by
  obtain ⟨⟨v⟩⟩ := v
  rcases v with _ | (_ | _)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem cospanLabel_nonempty {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) (v : FaceCospan.{u}ᵒᵖ) :
    (cospanLabel S T s v).Nonempty := by
  rcases cospanCases v with rfl | rfl | rfl
  · exact ⟨s, Finset.mem_singleton_self s⟩
  · exact ⟨s, hs⟩
  · exact ⟨s, ht⟩

private theorem cospanLabel_le_faceWedge {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (v : FaceCospan.{u}ᵒᵖ) :
    stdSimplex.face.{u} (cospanLabel S T s v) ≤ faceWedge S T := by
  rcases cospanCases v with rfl | rfl | rfl
  · exact ((stdSimplex.face_le_face_iff {s} S).2 (Finset.singleton_subset_iff.2 hs)).trans le_sup_left
  · exact le_sup_left
  · exact le_sup_right

private abbrev cospanData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) :
    FaceCospan.{u}ᵒᵖ ⥤ CategoryOfSimplices (faceWedge.{u} S T : SSet.{u}) :=
  simplexFaceDiagram (faceWedge S T).ι (cospanLabel S T s)
    (cospanLabel_subset S T s hs ht) (cospanLabel_nonempty S T s hs ht)
    (fun v ↦ (cospanLabel_le_faceWedge S T s hs v).trans (Subfunctor.range_ι _).ge)

private theorem isCofinal_cospanData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) (h : S ∩ T = {s}) :
    IsCofinal (nerveMap (cospanData.{u} S T s hs ht)) := by
  apply isCofinal_simplexFaceDiagram
  intro σ
  let A := Subcomplex.range (σ.simplex ≫ (faceWedge.{u} S T).ι)
  have hRange : A ≤ faceWedge S T := by
    dsimp only [A]
    rw [Subcomplex.range_comp]
    exact (Subcomplex.image_le_range _ _).trans (Subfunctor.range_ι _).le
  have hFaces : A ≤ stdSimplex.face S ∨ A ≤ stdSimplex.face T := by
    dsimp only [A] at *
    simp only [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff] at hRange ⊢
    exact hRange
  have hBoth (hS : A ≤ stdSimplex.face S) (hT : A ≤ stdSimplex.face T) :
      A ≤ stdSimplex.face {s} := by
    have hInf := le_inf hS hT
    rwa [stdSimplex.face_inter_face, h] at hInf
  have hLeft : cospanCenter.{u} ⟶ cospanLeft :=
    ((AsSmall.up).map WalkingCospan.Hom.inl).op
  have hRight : cospanCenter.{u} ⟶ cospanRight :=
    ((AsSmall.up).map WalkingCospan.Hom.inr).op
  by_cases hc : A ≤ stdSimplex.face {s}
  · refine ⟨cospanCenter, hc, fun v _ ↦ ?_⟩
    rcases cospanCases v with rfl | rfl | rfl
    · exact ⟨𝟙 _⟩
    · exact ⟨hLeft⟩
    · exact ⟨hRight⟩
  · rcases hFaces with hS | hT
    · refine ⟨cospanLeft, hS, fun v hv ↦ ?_⟩
      rcases cospanCases v with rfl | rfl | rfl
      · exact (hc hv).elim
      · exact ⟨𝟙 _⟩
      · exact (hc (hBoth hS hv)).elim
    · refine ⟨cospanRight, hT, fun v hv ↦ ?_⟩
      rcases cospanCases v with rfl | rfl | rfl
      · exact (hc hv).elim
      · exact (hc (hBoth hv hT)).elim
      · exact ⟨𝟙 _⟩

private def squareLabel {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (v : FaceSquare.{u}ᵒᵖ) : Finset (Fin (n + 1)) :=
  match v.unop with
  | .left _ => Finset.univ
  | .right x => cospanLabel S T s (op x)

private theorem squareLabel_subset {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) {x y : FaceSquare.{u}ᵒᵖ} (f : x ⟶ y) :
    squareLabel S T s x ⊆ squareLabel S T s y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  cases x with
  | left x =>
    cases y with
    | left y => exact Finset.Subset.rfl
    | right y => exact (Join.false_of_right_to_left f.unop).elim
  | right x =>
    cases y with
    | left y => exact Finset.subset_univ _
    | right y =>
      exact cospanLabel_subset S T s hs ht
        (show op x ⟶ op y from (ULift.down (show Join.Hom (.right y) (.right x) from f.unop)).op)

private theorem squareLabel_nonempty {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) (v : FaceSquare.{u}ᵒᵖ) :
    (squareLabel S T s v).Nonempty := by
  obtain ⟨v⟩ := v
  cases v with
  | left _ => exact ⟨s, Finset.mem_univ s⟩
  | right x => exact cospanLabel_nonempty S T s hs ht (op x)

private abbrev squareData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) :
    FaceSquare.{u}ᵒᵖ ⥤ CategoryOfSimplices (Δ[n] : SSet.{u}) :=
  simplexFaceDiagram (𝟙 Δ[n]) (squareLabel S T s)
    (squareLabel_subset S T s hs ht) (squareLabel_nonempty S T s hs ht)
    (fun _ ↦ (le_top : _ ≤ ⊤).trans (Subfunctor.range_eq_top _).ge)

private theorem isCofinal_squareData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hs : s ∈ S) (ht : s ∈ T) : IsCofinal (nerveMap (squareData.{u} S T s hs ht)) := by
  let v : Point.{u} := ULift.up 0
  let a : FaceSquare.{u}ᵒᵖ := op (Join.left v)
  have hTerminal : IsTerminal a := by
    refine IsTerminal.ofUniqueHom (fun x ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    obtain ⟨x⟩ := x
    cases x with
    | left x => exact (show Join.left v ⟶ Join.left x from ULift.up (homOfLE (Fin.zero_le _))).op
    | right x => exact (Join.edge v x).op
  exact isCofinal_simplexFaceDiagram_of_whole _ _ _ _ a hTerminal rfl

private abbrev cospanInclusion : FaceCospan.{u} ⥤ FaceSquare.{u} :=
  Join.inclRight Point FaceCospan

private theorem cospanInclusion_comp_squareData {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hs : s ∈ S) (ht : s ∈ T) :
    cospanInclusion.{u}.op ⋙ squareData.{u} S T s hs ht =
      cospanData.{u} S T s hs ht ⋙ CategoryOfSimplices.map (faceWedge S T).ι := by
  rw [squareData, simplexFaceDiagram_precomp]
  symm
  exact simplexFaceDiagram_comp_map _ _ _ (Category.comp_id _) _ _ _ _ _

private theorem nerveMap_comp {I J K : Type u} [Category.{u} I] [Category.{u} J]
    [Category.{u} K] (F : I ⥤ J) (G : J ⥤ K) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  nerveFunctor.map_comp (show Cat.of I ⟶ Cat.of J from Cat.Hom.ofFunctor F)
    (show Cat.of J ⟶ Cat.of K from Cat.Hom.ofFunctor G)

private theorem nerveMap_id (J : Type u) [Category.{u} J] : nerveMap (𝟭 J) = 𝟙 (nerve J) :=
  nerveFunctor.map_id (Cat.of J)

private def nerveOppositeIso (J : Type u) [Category.{u} J] : nerve J ≅ (nerve Jᵒᵖ).op where
  hom := nerveMap (opOpEquivalence J).inverse ≫ (nerveOpIso Jᵒᵖ).hom
  inv := (nerveOpIso Jᵒᵖ).inv ≫ nerveMap (opOpEquivalence J).functor
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← nerveMap_comp]
    rfl
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (nerveMap (opOpEquivalence J).functor),
      ← nerveMap_comp]
    change (nerveOpIso Jᵒᵖ).inv ≫ nerveMap (𝟭 _) ≫ (nerveOpIso Jᵒᵖ).hom = _
    rw [nerveMap_id, Category.id_comp, Iso.inv_hom_id]

private theorem nerveOppositeIso_natural {I J : Type u} [Category.{u} I] [Category.{u} J]
    (F : I ⥤ J) :
    nerveMap F ≫ (nerveOppositeIso J).hom =
      (nerveOppositeIso I).hom ≫ opFunctor.map (nerveMap F.op) := by
  dsimp only [nerveOppositeIso]
  rw [Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom,
    ← Category.assoc, ← Category.assoc, ← nerveMap_comp, ← nerveMap_comp]
  rfl

private def squareShapeIso : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≅
    nerve FaceSquare.{u} :=
  simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).prod (Iso.refl _)) ≪≫
    (nerveJoinIso Point FaceCospan).symm

private theorem squareShapeIso_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ squareShapeIso.hom =
      nerveMap cospanInclusion.{u} := by
  rw [squareShapeIso, Iso.trans_hom, ← Category.assoc]
  change (simplicialJoinInr Δ[0] (nerve FaceCospan) ≫
    simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve FaceCospan))) ≫
      (nerveJoinIso Point FaceCospan).inv = _
  rw [simplicialJoinInr_naturality, Category.id_comp]
  exact nerveJoinIso_inr Point FaceCospan

private def squareIndexMap {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hs : s ∈ S) (ht : s ∈ T) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ index.obj Δ[n] :=
  (squareShapeIso ≪≫ nerveOppositeIso FaceSquare).hom ≫
    opFunctor.map (nerveMap (squareData S T s hs ht))

/-- The coherent square of the actual face restrictions of a simplicial
object. Its cone point is the whole standard simplex, the two legs are the
selected faces, and the cospan target is their common vertex. -/
def faceSquareDiagram {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  exact squareIndexMap S T s (Finset.mem_inter.1 hs).1 (Finset.mem_inter.1 hs).2 ≫
    diagram U Δ[n]

private abbrev cospanIndexMap {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hs : s ∈ S) (ht : s ∈ T) :
    nerve FaceCospan.{u} ⟶ index.obj (faceWedge.{u} S T : SSet.{u}) :=
  (nerveOppositeIso FaceCospan).hom ≫ opFunctor.map (nerveMap (cospanData S T s hs ht))

private theorem squareIndexMap_inr {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hs : s ∈ S) (ht : s ∈ T) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ squareIndexMap S T s hs ht =
      cospanIndexMap S T s hs ht ≫ index.map (faceWedge S T).ι := by
  rw [squareIndexMap, Iso.trans_hom, ← Category.assoc, ← Category.assoc, squareShapeIso_inr,
    nerveOppositeIso_natural, Category.assoc, cospanIndexMap, Category.assoc]
  congr 1
  change opFunctor.map (nerveMap cospanInclusion.op) ≫ opFunctor.map (nerveMap _) =
    opFunctor.map (nerveMap _) ≫ opFunctor.map (nerveMap (CategoryOfSimplices.map (faceWedge S T).ι))
  rw [← Functor.map_comp, ← Functor.map_comp, ← nerveMap_comp, ← nerveMap_comp,
    cospanInclusion_comp_squareData]

set_option maxHeartbeats 600000 in
/-- The actual wedge restriction is a categorical equivalence exactly
when the square of the four specified faces is a pullback. -/
theorem categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram
    {C : SSet.{u}} [C.Quasicategory] (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    SimplicialMap.IsCategoricalEquivalence (restrict U (faceWedge S T).ι) ↔
      IsLimitDiagram (faceSquareDiagram U S T s h) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hS, hT⟩ := Finset.mem_inter.1 hs
  let a := squareIndexMap.{u} S T s hS hT
  let b := cospanIndexMap.{u} S T s hS hT
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})
  let g := index.map (faceWedge.{u} S T).ι
  let p := diagram U Δ[n]
  let q := diagram U (faceWedge S T)
  have hIndex : i ≫ a = b ≫ g := squareIndexMap_inr S T s hS hT
  have hDiag : g ≫ p = q := diagram_natural U _
  have hleft : categoricalEquivalences (simplicialOvercategoryRestrict a (p := p) rfl) :=
    categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
      (squareShapeIso ≪≫ nerveOppositeIso FaceSquare) (nerveMap (squareData S T s hS hT)) p
      (isCofinal_squareData S T s hS hT)
  have hright : categoricalEquivalences (simplicialOvercategoryRestrict b (p := q) rfl) :=
    categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
      (nerveOppositeIso FaceCospan) (nerveMap (cospanData S T s hS hT)) q
      (isCofinal_cospanData S T s hS hT h)
  refine (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).trans ?_
  have hSq := categoricalEquivalences_overcategoryRestrict_iff_of_square
    i g a b hIndex p q hDiag hleft hright
  exact hSq.trans (categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram (a ≫ p))

/-! ### Corners of squares indexed by the walking cospan -/

/-- The corner `one` of the walking cospan, as a vertex of the square shape
`Δ⁰ ⋆ N(FaceCospan)`. -/
@[expose] def cospanSquareCorner :
    (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})) _⦋0⦌ :=
  (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))

/-- Postcomposition commutes with taking the face squares of a simplicial object. -/
theorem faceSquareDiagram_comp {C D : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    (F : C ⟶ D) {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceSquareDiagram (U ≫ F) S T s h = faceSquareDiagram U S T s h ≫ F := by
  simp only [faceSquareDiagram, diagram, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The corner of every face square of a simplicial object `U` is the value of `U` at `[0]`. -/
theorem faceSquareDiagram_corner {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌) cospanSquareCorner =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  have key : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
      faceSquareDiagram U S T s h =
      nerveMap cospanInclusion.{u} ≫ (nerveOppositeIso FaceSquare.{u}).hom ≫
        SSet.opFunctor.map (nerveMap (squareData S T s (Finset.mem_inter.1 hs).1
          (Finset.mem_inter.1 hs).2)) ≫ diagram U Δ[n] := by
    simp only [faceSquareDiagram, squareIndexMap, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), squareShapeIso_inr]
  have hc := ConcreteCategory.congr_hom (congr_app key (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))
  refine hc.trans ?_
  have hw : (nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌)
      ((nerveMap cospanInclusion.{u}).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj WalkingCospan.one))) =
      SSet.opObjEquiv.symm
        (nerveVertex (op (Join.right (AsSmall.up.obj WalkingCospan.one)) : FaceSquare.{u}ᵒᵖ)) := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  change U.app (op ⦋0⦌) ((projection Δ[n]).app (op ⦋0⦌)
      ((SSet.opFunctor.map (nerveMap (squareData S T s (Finset.mem_inter.1 hs).1
        (Finset.mem_inter.1 hs).2))).app (op ⦋0⦌)
        ((nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌)
          ((nerveMap cospanInclusion.{u}).app (op ⦋0⦌)
            (nerveVertex (AsSmall.up.obj WalkingCospan.one)))))) = _
  rw [hw]
  refine congrArg (U.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  change AsSmall.up.obj ⦋((squareData S T s (Finset.mem_inter.1 hs).1
    (Finset.mem_inter.1 hs).2).obj (op (Join.right (AsSmall.up.obj WalkingCospan.one)))).dim⦌ =
      AsSmall.up.obj ⦋0⦌
  rw [simplexFaceDiagram_obj_dim]
  change AsSmall.up.obj ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ = AsSmall.up.obj ⦋0⦌
  rw [Finset.card_singleton]

private def faceCospanSquarePoint (x : WalkingCospan) : Fin 2 × Fin 2 :=
  match x with
  | some WalkingPair.left => (1, 0)
  | some WalkingPair.right => (0, 1)
  | none => (1, 1)

private theorem faceCospanSquarePoint_le {x y : WalkingCospan} (f : x ⟶ y) :
    faceCospanSquarePoint x ≤ faceCospanSquarePoint y := by
  change WidePullbackShape.Hom x y at f
  cases f with
  | id => exact le_rfl
  | term j => cases j <;> decide

private theorem faceCospanSquarePoint_injective : Function.Injective faceCospanSquarePoint := by
  intro x y h
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    first | rfl | exact absurd h (by decide)

/-- The walking cospan as the cospan `(1, 0) → (1, 1) ← (0, 1)` in the square poset. -/
private def faceCospanToSquare : FaceCospan.{u} ⥤ SquarePoset.{u} where
  obj x := ULift.up (faceCospanSquarePoint (AsSmall.down.obj x))
  map f := homOfLE (faceCospanSquarePoint_le (AsSmall.down.map f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance mono_nerveMap_faceCospanToSquare : Mono (nerveMap faceCospanToSquare.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  have hObj (i : Fin (d.unop.len + 1)) : x.obj i = y.obj i := by
    have hi := congrArg (fun z : ComposableArrows SquarePoset.{u} d.unop.len ↦ z.obj i) h
    change ULift.up (faceCospanSquarePoint (AsSmall.down.obj (x.obj i))) =
      ULift.up (faceCospanSquarePoint (AsSmall.down.obj (y.obj i))) at hi
    have := faceCospanSquarePoint_injective (ULift.up_injective hi)
    exact ULift.ext this
  exact Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hObj i))
    (fun _ ↦ Subsingleton.elim _ _)) hObj (fun _ ↦ rfl)

/-- The nerve of the walking cospan is a finite simplicial set. -/
theorem finite_nerve_faceCospan : (nerve FaceCospan.{u}).Finite := by
  have : (nerve SquarePoset.{u}).Finite := SSet.finite_of_iso squareIsoNerve
  exact SSet.finite_of_mono (nerveMap faceCospanToSquare.{u})

end

end HigherToposTheory.SimplicialObjectRestriction

namespace HigherToposTheory

open SimplicialObjectRestriction

/-- **HTT Proposition 6.1.2.6.** All eight criteria for a groupoid object,
using the original overcategories of the shape restrictions and the
actual face square. The first test includes nonmonic shape maps. -/
theorem simplicialObjectRestriction_criteria {C : SSet.{u}} [C.Quasicategory]
    (U : (simplexCategoryNerve.{u}).op ⟶ C) : List.TFAE
      [(∀ {K L : SSet.{u}} (f : K ⟶ L), simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → SimplicialMap.IsCategoricalEquivalence (restrict U f)),
       (∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → SimplicialMap.IsCategoricalEquivalence (restrict U f)),
       (∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
          Function.Bijective (f.app (op ⦋0⦌)) → trivialKanFibrations (restrict U f)),
       (∀ n (i : Fin (n + 3)), SimplicialMap.IsCategoricalEquivalence (restrict U (horn (n + 2) i).ι)),
       (∀ n (i : Fin (n + 3)), trivialKanFibrations (restrict U (horn (n + 2) i).ι)),
       (∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
          S ∩ T = {s} → SimplicialMap.IsCategoricalEquivalence (restrict U (faceWedge S T).ι)),
       (∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
          S ∩ T = {s} → trivialKanFibrations (restrict U (faceWedge S T).ι)),
       (∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
          ∀ h : S ∩ T = {s}, IsLimitDiagram (faceSquareDiagram U S T s h))] := by
  have hh := simplicialObjectRestriction_hornCriteria U
  tfae_have 1 ↔ 2 := hh.out 1 2
  tfae_have 2 ↔ 3 := hh.out 2 3
  tfae_have 3 ↔ 4 := hh.out 3 4
  tfae_have 4 ↔ 5 := hh.out 4 5
  tfae_have 1 → 6 := by
    intro h _ S T s cover inter
    exact categoricalEquivalence_restrict_faceWedge_of_weakEquivalence U h S T s cover inter
  tfae_have 6 ↔ 7 := by
    constructor
    · intro h n S T s cover inter
      exact (categoricalEquivalence_restrict_faceWedge_iff U S T).1 (h n S T s cover inter)
    · intro h n S T s cover inter
      exact (categoricalEquivalence_restrict_faceWedge_iff U S T).2 (h n S T s cover inter)
  tfae_have 7 → 5 := trivialKanFibrations_restrict_horn_of_faceWedge U
  tfae_have 6 ↔ 8 := by
    constructor
    · intro h n S T s cover inter
      exact (categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram U S T s inter).1
        (h n S T s cover inter)
    · intro h n S T s cover inter
      exact (categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram U S T s inter).2
        (h n S T s cover inter)
  tfae_finish

end HigherToposTheory
