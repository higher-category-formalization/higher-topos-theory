module

public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import HigherToposTheory.Chapter1.ReedyModelStructure
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.End

import Mathlib.Order.Zorn

/-!
# The coend left Quillen bifunctor on Reedy diagram categories

[HTT Proposition A.2.9.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=865),
April 9, 2017, printed pp. 847–848, with the correction from
[Hub #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852).

For any bifunctor `tensor : A ⥤ B ⥤ C` and index category `J`, we define the coend
bifunctor `coendBifunctor tensor : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ C` using Mathlib's `Limits.coend`,
identify it canonically with Lurie's explicit coequalizer
`∐_{j → j'} F(j) ⊗ G(j') ⇉ ∐_j F(j) ⊗ G(j)`, prove that it preserves colimits separately
whenever `tensor` does, and prove that for any Reedy category `R : ReedyCategory J` with
trivial distinguished endomorphisms (`R.HasTrivialEndomorphisms`) and any left Quillen
bifunctor `tensor`, the coend bifunctor is a left Quillen bifunctor with respect to the
Reedy model structures on `J ⥤ A` and `Jᵒᵖ ⥤ B`.

The counterexample in `Examples/ReedyCoendQuillenBifunctor.lean` shows that without
`R.HasTrivialEndomorphisms`, the printed statement of Proposition A.2.9.26 fails even for
`A = B = C = Type` with the Cartesian product.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe u v wA zA wB zB wC zC w₁ w₂

namespace HigherToposTheory.ReedyCategory

section CoendBifunctor

variable {J : Type u} [Category.{v} J]
variable {A : Type wA} [Category.{zA} A]
variable {B : Type wB} [Category.{zB} B]
variable {C : Type wC} [Category.{zC} C]

/-- The `Jᵒᵖ ⥤ J ⥤ C` diagram `(Opposite.op j', j) ↦ (tensor.obj (F.obj j)).obj (G.obj (Opposite.op j'))`
whose coend is `∫_J (F, G)`. -/
def coendDiagram (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B) : Jᵒᵖ ⥤ J ⥤ C where
  obj j' := F ⋙ tensor.flip.obj (G.obj j')
  map {j₁' j₂'} u := Functor.whiskerLeft F (tensor.flip.map (G.map u))
  map_id j' := by
    ext j
    change (tensor.obj (F.obj j)).map (G.map (𝟙 j')) = 𝟙 _
    rw [G.map_id, CategoryTheory.Functor.map_id]
  map_comp {j₁' j₂' j₃'} u v := by
    ext j
    change (tensor.obj (F.obj j)).map (G.map (u ≫ v)) =
      (tensor.obj (F.obj j)).map (G.map u) ≫ (tensor.obj (F.obj j)).map (G.map v)
    rw [G.map_comp, CategoryTheory.Functor.map_comp]

/-- Naturality of `coendDiagram` in the first diagram argument `F : J ⥤ A`. -/
def coendDiagramMapLeft (tensor : A ⥤ B ⥤ C) {F F' : J ⥤ A} (f : F ⟶ F') (G : Jᵒᵖ ⥤ B) :
    coendDiagram tensor F G ⟶ coendDiagram tensor F' G where
  app j' := Functor.whiskerRight f (tensor.flip.obj (G.obj j'))
  naturality {j₁' j₂'} u := by
    ext j
    change (tensor.obj (F.obj j)).map (G.map u) ≫ (tensor.map (f.app j)).app (G.obj j₂') =
      (tensor.map (f.app j)).app (G.obj j₁') ≫ (tensor.obj (F'.obj j)).map (G.map u)
    exact (tensor.map (f.app j)).naturality (G.map u)

/-- Naturality of `coendDiagram` in the second diagram argument `G : Jᵒᵖ ⥤ B`. -/
def coendDiagramMapRight (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) {G G' : Jᵒᵖ ⥤ B} (g : G ⟶ G') :
    coendDiagram tensor F G ⟶ coendDiagram tensor F G' where
  app j' := Functor.whiskerLeft F (tensor.flip.map (g.app j'))
  naturality {j₁' j₂'} u := by
    ext j
    change (tensor.obj (F.obj j)).map (G.map u) ≫ (tensor.obj (F.obj j)).map (g.app j₂') =
      (tensor.obj (F.obj j)).map (g.app j₁') ≫ (tensor.obj (F.obj j)).map (G'.map u)
    rw [← Functor.map_comp, ← Functor.map_comp, g.naturality]

variable [HasColimitsOfSize.{max u v, max u v} C]

set_option backward.isDefEq.respectTransparency false in
/-- The coend bifunctor `∫_J : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ C` sending `(F, G)` to
`coend (coendDiagram tensor F G)`. -/
noncomputable def coendBifunctor (tensor : A ⥤ B ⥤ C) : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ C where
  obj F :=
    { obj := fun G ↦ coend (coendDiagram tensor F G)
      map := fun g ↦ coend.map (coendDiagramMapRight tensor F g)
      map_id := fun G ↦ by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map, Category.comp_id]
        change (tensor.obj (F.obj j)).map (𝟙 (G.obj (Opposite.op j))) ≫ _ = _
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      map_comp := fun {G₁ G₂ G₃} g₁ g₂ ↦ by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map_assoc, coend.ι_map, coend.ι_map, ← Category.assoc]
        change (tensor.obj (F.obj j)).map (g₁.app (Opposite.op j) ≫ g₂.app (Opposite.op j)) ≫ _ =
          ((tensor.obj (F.obj j)).map (g₁.app (Opposite.op j)) ≫
            (tensor.obj (F.obj j)).map (g₂.app (Opposite.op j))) ≫ _
        rw [CategoryTheory.Functor.map_comp] }
  map {F F'} f :=
    { app := fun G ↦ coend.map (coendDiagramMapLeft tensor f G)
      naturality := fun {G G'} g ↦ by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map_assoc, coend.ι_map, coend.ι_map_assoc, coend.ι_map,
          ← Category.assoc, ← Category.assoc]
        change ((tensor.obj (F.obj j)).map (g.app (Opposite.op j)) ≫
            (tensor.map (f.app j)).app (G'.obj (Opposite.op j))) ≫ _ =
          ((tensor.map (f.app j)).app (G.obj (Opposite.op j)) ≫
            (tensor.obj (F'.obj j)).map (g.app (Opposite.op j))) ≫ _
        rw [(tensor.map (f.app j)).naturality (g.app (Opposite.op j))] }
  map_id F := by
    ext G j
    change coend.ι (coendDiagram tensor F G) j ≫ coend.map (coendDiagramMapLeft tensor (𝟙 F) G) =
      coend.ι (coendDiagram tensor F G) j ≫ 𝟙 _
    rw [coend.ι_map, Category.comp_id]
    change (tensor.map (𝟙 (F.obj j))).app (G.obj (Opposite.op j)) ≫ _ = _
    rw [tensor.map_id, NatTrans.id_app]
    exact Category.id_comp _
  map_comp {F₁ F₂ F₃} f₁ f₂ := by
    ext G j
    change coend.ι (coendDiagram tensor F₁ G) j ≫ coend.map (coendDiagramMapLeft tensor (f₁ ≫ f₂) G) =
      coend.ι (coendDiagram tensor F₁ G) j ≫ coend.map (coendDiagramMapLeft tensor f₁ G) ≫
        coend.map (coendDiagramMapLeft tensor f₂ G)
    rw [coend.ι_map, coend.ι_map_assoc, coend.ι_map, ← Category.assoc]
    change (tensor.map (f₁.app j ≫ f₂.app j)).app (G.obj (Opposite.op j)) ≫ _ =
      ((tensor.map (f₁.app j)).app (G.obj (Opposite.op j)) ≫
        (tensor.map (f₂.app j)).app (G.obj (Opposite.op j))) ≫ _
    rw [tensor.map_comp, NatTrans.comp_app]

/-- Canonical cowedge inclusion `(tensor.obj (F.obj j)).obj (G.obj (op j)) ⟶ ∫_J (F, G)`. -/
noncomputable def coendBifunctor.ι (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B) (j : J) :
    (tensor.obj (F.obj j)).obj (G.obj (Opposite.op j)) ⟶ ((coendBifunctor tensor).obj F).obj G :=
  coend.ι (coendDiagram tensor F G) j

/-- Universal property of `((coendBifunctor tensor).obj F).obj G`: construct a morphism out of
the coend from a cowedge. -/
noncomputable def coendBifunctor.desc (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B)
    {E : C} (d : ∀ j : J, (tensor.obj (F.obj j)).obj (G.obj (Opposite.op j)) ⟶ E)
    (hd : ∀ ⦃i j : J⦄ (u : i ⟶ j),
      (tensor.obj (F.obj i)).map (G.map u.op) ≫ d i =
        (tensor.map (F.map u)).app (G.obj (Opposite.op j)) ≫ d j) :
    ((coendBifunctor tensor).obj F).obj G ⟶ E :=
  coend.desc (F := coendDiagram tensor F G) d hd

@[reassoc (attr := simp)]
theorem coendBifunctor.ι_desc (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B)
    {E : C} (d : ∀ j : J, (tensor.obj (F.obj j)).obj (G.obj (Opposite.op j)) ⟶ E)
    (hd : ∀ ⦃i j : J⦄ (u : i ⟶ j),
      (tensor.obj (F.obj i)).map (G.map u.op) ≫ d i =
        (tensor.map (F.map u)).app (G.obj (Opposite.op j)) ≫ d j) (j : J) :
    coendBifunctor.ι tensor F G j ≫ coendBifunctor.desc tensor F G d hd = d j :=
  coend.ι_desc (F := coendDiagram tensor F G) d hd j

theorem coendBifunctor.hom_ext (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B)
    {E : C} {φ ψ : ((coendBifunctor tensor).obj F).obj G ⟶ E}
    (h : ∀ j : J, coendBifunctor.ι tensor F G j ≫ φ = coendBifunctor.ι tensor F G j ≫ ψ) :
    φ = ψ :=
  coend.hom_ext h

/-- Canonical identification of `((coendBifunctor tensor).obj F).obj G` with Lurie's explicit
coequalizer of `∐_{j → j'} F(j) ⊗ G(j') ⇉ ∐_j F(j) ⊗ G(j)`. -/
noncomputable def coendBifunctorIsoCoequalizer (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B) :
    letI : HasColimitsOfShape (Discrete (multispanShapeCoend J).R) C :=
      (hasColimitsOfSizeOfUnivLE.{max u v, max u v, u, u} C).has_colimits_of_shape _
    ((coendBifunctor tensor).obj F).obj G ≅
      coequalizer (multispanIndexCoend (coendDiagram tensor F G)).fstSigmaMap
        (multispanIndexCoend (coendDiagram tensor F G)).sndSigmaMap :=
  letI : HasColimitsOfShape (Discrete (multispanShapeCoend J).R) C :=
    (hasColimitsOfSizeOfUnivLE.{max u v, max u v, u, u} C).has_colimits_of_shape _
  Multicoequalizer.isoCoequalizer (multispanIndexCoend (coendDiagram tensor F G))

@[reassoc]
theorem coend_condition (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) (G : Jᵒᵖ ⥤ B)
    {i j : J} (u : i ⟶ j) :
    (tensor.obj (F.obj i)).map (G.map u.op) ≫ coendBifunctor.ι tensor F G i =
      (tensor.map (F.map u)).app (G.obj (Opposite.op j)) ≫ coendBifunctor.ι tensor F G j :=
  coend.condition (coendDiagram tensor F G) u

@[reassoc (attr := simp)]
theorem coend_ι_mapLeft (tensor : A ⥤ B ⥤ C) {F F' : J ⥤ A} (f : F ⟶ F') (G : Jᵒᵖ ⥤ B) (j : J) :
    coendBifunctor.ι tensor F G j ≫ ((coendBifunctor tensor).map f).app G =
      (tensor.map (f.app j)).app (G.obj (Opposite.op j)) ≫ coendBifunctor.ι tensor F' G j :=
  coend.ι_map (coendDiagramMapLeft tensor f G) j

@[reassoc (attr := simp)]
theorem coend_ι_mapRight (tensor : A ⥤ B ⥤ C) (F : J ⥤ A) {G G' : Jᵒᵖ ⥤ B} (g : G ⟶ G') (j : J) :
    coendBifunctor.ι tensor F G j ≫ ((coendBifunctor tensor).obj F).map g =
      (tensor.obj (F.obj j)).map (g.app (Opposite.op j)) ≫ coendBifunctor.ι tensor F G' j :=
  coend.ι_map (coendDiagramMapRight tensor F g) j

end CoendBifunctor

section SeparateColimitPreservation

variable {J : Type u} [Category.{v} J]
variable {A : Type wA} [Category.{zA} A]
variable {B : Type wB} [Category.{zB} B]
variable {C : Type wC} [Category.{zC} C]
variable [HasColimitsOfSize.{max u v, max u v} C]

/-- If `B` has colimits of shape `K` and `tensor.obj a` preserves colimits of shape `K` for
every `a : A`, then `(coendBifunctor tensor).obj F` preserves colimits of shape `K`. -/
theorem preservesColimitsOfShape_coendBifunctor_obj (tensor : A ⥤ B ⥤ C) (F : J ⥤ A)
    {K : Type w₁} [Category.{w₂} K] [HasColimitsOfShape K B]
    [∀ a : A, PreservesColimitsOfShape K (tensor.obj a)] :
    PreservesColimitsOfShape K ((coendBifunctor tensor).obj F) := by
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hcj : ∀ j : J,
      IsColimit ((tensor.obj (F.obj j)).mapCocone
        (((evaluation Jᵒᵖ B).obj (Opposite.op j)).mapCocone c)) :=
    fun j ↦ isColimitOfPreserves (tensor.obj (F.obj j))
      (isColimitOfPreserves ((evaluation Jᵒᵖ B).obj (Opposite.op j)) hc)
  have hcj2 : ∀ (i j : J),
      IsColimit ((tensor.obj (F.obj i)).mapCocone
        (((evaluation Jᵒᵖ B).obj (Opposite.op j)).mapCocone c)) :=
    fun i j ↦ isColimitOfPreserves (tensor.obj (F.obj i))
      (isColimitOfPreserves ((evaluation Jᵒᵖ B).obj (Opposite.op j)) hc)
  let mkD : ∀ (s : Cocone (D ⋙ (coendBifunctor tensor).obj F)) (j : J),
      (tensor.obj (F.obj j)).obj (c.pt.obj (Opposite.op j)) ⟶ s.pt := fun s j ↦
    (hcj j).desc
      { pt := s.pt
        ι :=
          { app := fun k ↦ coendBifunctor.ι tensor F (D.obj k) j ≫ s.ι.app k
            naturality := fun {k₁ k₂} α ↦ by
              change (tensor.obj (F.obj j)).map ((D.map α).app (Opposite.op j)) ≫
                  coendBifunctor.ι tensor F (D.obj k₂) j ≫ s.ι.app k₂ =
                (coendBifunctor.ι tensor F (D.obj k₁) j ≫ s.ι.app k₁) ≫ 𝟙 _
              rw [Category.comp_id, ← Category.assoc, ← coend_ι_mapRight, Category.assoc]
              exact congrArg (coendBifunctor.ι tensor F (D.obj k₁) j ≫ ·) (s.w α) } }
  have hmkD_fac : ∀ (s : Cocone (D ⋙ (coendBifunctor tensor).obj F)) (j : J) (k : K),
      (tensor.obj (F.obj j)).map ((c.ι.app k).app (Opposite.op j)) ≫ mkD s j =
        coendBifunctor.ι tensor F (D.obj k) j ≫ s.ι.app k :=
    fun s j k ↦ (hcj j).fac _ k
  refine
    { desc := fun s ↦
        coendBifunctor.desc tensor F c.pt (mkD s) (by
          intro i j u
          apply (hcj2 i j).hom_ext
          intro k
          change (tensor.obj (F.obj i)).map ((c.ι.app k).app (Opposite.op j)) ≫
              (tensor.obj (F.obj i)).map (c.pt.map u.op) ≫ mkD s i =
            (tensor.obj (F.obj i)).map ((c.ι.app k).app (Opposite.op j)) ≫
              (tensor.map (F.map u)).app (c.pt.obj (Opposite.op j)) ≫ mkD s j
          have hnat : (D.obj k).map u.op ≫ (c.ι.app k).app (Opposite.op i) =
              (c.ι.app k).app (Opposite.op j) ≫ c.pt.map u.op :=
            (c.ι.app k).naturality u.op
          have htnat : (tensor.obj (F.obj i)).map ((c.ι.app k).app (Opposite.op j)) ≫
              (tensor.map (F.map u)).app (c.pt.obj (Opposite.op j)) =
            (tensor.map (F.map u)).app ((D.obj k).obj (Opposite.op j)) ≫
              (tensor.obj (F.obj j)).map ((c.ι.app k).app (Opposite.op j)) :=
            (tensor.map (F.map u)).naturality ((c.ι.app k).app (Opposite.op j))
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← hnat,
            CategoryTheory.Functor.map_comp, Category.assoc, hmkD_fac s i k,
            ← Category.assoc, coend_condition tensor F (D.obj k) u, Category.assoc,
            ← hmkD_fac s j k, ← Category.assoc, ← htnat, Category.assoc])
      fac := fun s k ↦ by
        apply coendBifunctor.hom_ext
        intro j
        change coendBifunctor.ι tensor F (D.obj k) j ≫
            ((coendBifunctor tensor).obj F).map (c.ι.app k) ≫ coendBifunctor.desc _ _ _ _ _ =
          coendBifunctor.ι tensor F (D.obj k) j ≫ s.ι.app k
        rw [← Category.assoc, coend_ι_mapRight, Category.assoc, coendBifunctor.ι_desc]
        exact hmkD_fac s j k
      uniq := fun s m hm ↦ by
        apply coendBifunctor.hom_ext
        intro j
        rw [coendBifunctor.ι_desc]
        apply (hcj j).hom_ext
        intro k
        change (tensor.obj (F.obj j)).map ((c.ι.app k).app (Opposite.op j)) ≫
            coendBifunctor.ι tensor F c.pt j ≫ m =
          (tensor.obj (F.obj j)).map ((c.ι.app k).app (Opposite.op j)) ≫ mkD s j
        have hi : coendBifunctor.ι tensor F (D.obj k) j ≫
            ((coendBifunctor tensor).obj F).map (c.ι.app k) =
            (tensor.obj (F.obj j)).map ((c.ι.app k).app (Opposite.op j)) ≫
              coendBifunctor.ι tensor F c.pt j :=
          coend_ι_mapRight tensor F (c.ι.app k) j
        rw [hmkD_fac s j k, ← Category.assoc, ← hi, Category.assoc]
        exact congrArg (coendBifunctor.ι tensor F (D.obj k) j ≫ ·) (hm k) }

/-- If `A` has colimits of shape `K` and `tensor.flip.obj b` preserves colimits of shape `K` for
every `b : B`, then `(coendBifunctor tensor).flip.obj G` preserves colimits of shape `K`. -/
theorem preservesColimitsOfShape_coendBifunctor_flip_obj (tensor : A ⥤ B ⥤ C) (G : Jᵒᵖ ⥤ B)
    {K : Type w₁} [Category.{w₂} K] [HasColimitsOfShape K A]
    [∀ b : B, PreservesColimitsOfShape K (tensor.flip.obj b)] :
    PreservesColimitsOfShape K ((coendBifunctor tensor).flip.obj G) := by
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hcj : ∀ j : J,
      IsColimit ((tensor.flip.obj (G.obj (Opposite.op j))).mapCocone
        (((evaluation J A).obj j).mapCocone c)) :=
    fun j ↦ isColimitOfPreserves (tensor.flip.obj (G.obj (Opposite.op j)))
      (isColimitOfPreserves ((evaluation J A).obj j) hc)
  have hcj2 : ∀ (i j : J),
      IsColimit ((tensor.flip.obj (G.obj (Opposite.op j))).mapCocone
        (((evaluation J A).obj i).mapCocone c)) :=
    fun i j ↦ isColimitOfPreserves (tensor.flip.obj (G.obj (Opposite.op j)))
      (isColimitOfPreserves ((evaluation J A).obj i) hc)
  let mkD : ∀ (s : Cocone (D ⋙ (coendBifunctor tensor).flip.obj G)) (j : J),
      (tensor.obj (c.pt.obj j)).obj (G.obj (Opposite.op j)) ⟶ s.pt := fun s j ↦
    (hcj j).desc
      { pt := s.pt
        ι :=
          { app := fun k ↦ coendBifunctor.ι tensor (D.obj k) G j ≫ s.ι.app k
            naturality := fun {k₁ k₂} α ↦ by
              change (tensor.map ((D.map α).app j)).app (G.obj (Opposite.op j)) ≫
                  coendBifunctor.ι tensor (D.obj k₂) G j ≫ s.ι.app k₂ =
                (coendBifunctor.ι tensor (D.obj k₁) G j ≫ s.ι.app k₁) ≫ 𝟙 _
              rw [Category.comp_id, ← Category.assoc, ← coend_ι_mapLeft, Category.assoc]
              exact congrArg (coendBifunctor.ι tensor (D.obj k₁) G j ≫ ·) (s.w α) } }
  have hmkD_fac : ∀ (s : Cocone (D ⋙ (coendBifunctor tensor).flip.obj G)) (j : J) (k : K),
      (tensor.map ((c.ι.app k).app j)).app (G.obj (Opposite.op j)) ≫ mkD s j =
        coendBifunctor.ι tensor (D.obj k) G j ≫ s.ι.app k :=
    fun s j k ↦ (hcj j).fac _ k
  refine
    { desc := fun s ↦
        coendBifunctor.desc tensor c.pt G (mkD s) (by
          intro i j u
          apply (hcj2 i j).hom_ext
          intro k
          change (tensor.map ((c.ι.app k).app i)).app (G.obj (Opposite.op j)) ≫
              (tensor.obj (c.pt.obj i)).map (G.map u.op) ≫ mkD s i =
            (tensor.map ((c.ι.app k).app i)).app (G.obj (Opposite.op j)) ≫
              (tensor.map (c.pt.map u)).app (G.obj (Opposite.op j)) ≫ mkD s j
          have hnat : (D.obj k).map u ≫ (c.ι.app k).app j =
              (c.ι.app k).app i ≫ c.pt.map u :=
            (c.ι.app k).naturality u
          have htnat : (tensor.obj ((D.obj k).obj i)).map (G.map u.op) ≫
              (tensor.map ((c.ι.app k).app i)).app (G.obj (Opposite.op i)) =
            (tensor.map ((c.ι.app k).app i)).app (G.obj (Opposite.op j)) ≫
              (tensor.obj (c.pt.obj i)).map (G.map u.op) :=
            (tensor.map ((c.ι.app k).app i)).naturality (G.map u.op)
          rw [← Category.assoc, ← htnat, Category.assoc, hmkD_fac s i k,
            ← Category.assoc, coend_condition tensor (D.obj k) G u, Category.assoc,
            ← hmkD_fac s j k, ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp,
            hnat, tensor.map_comp, NatTrans.comp_app, Category.assoc])
      fac := fun s k ↦ by
        apply coendBifunctor.hom_ext
        intro j
        change coendBifunctor.ι tensor (D.obj k) G j ≫
            ((coendBifunctor tensor).map (c.ι.app k)).app G ≫ coendBifunctor.desc _ _ _ _ _ =
          coendBifunctor.ι tensor (D.obj k) G j ≫ s.ι.app k
        rw [← Category.assoc, coend_ι_mapLeft, Category.assoc, coendBifunctor.ι_desc]
        exact hmkD_fac s j k
      uniq := fun s m hm ↦ by
        apply coendBifunctor.hom_ext
        intro j
        rw [coendBifunctor.ι_desc]
        apply (hcj j).hom_ext
        intro k
        change (tensor.map ((c.ι.app k).app j)).app (G.obj (Opposite.op j)) ≫
            coendBifunctor.ι tensor c.pt G j ≫ m =
          (tensor.map ((c.ι.app k).app j)).app (G.obj (Opposite.op j)) ≫ mkD s j
        have hi : coendBifunctor.ι tensor (D.obj k) G j ≫
            ((coendBifunctor tensor).map (c.ι.app k)).app G =
            (tensor.map ((c.ι.app k).app j)).app (G.obj (Opposite.op j)) ≫
              coendBifunctor.ι tensor c.pt G j :=
          coend_ι_mapLeft tensor (c.ι.app k) G j
        rw [hmkD_fac s j k, ← Category.assoc, ← hi, Category.assoc]
        exact congrArg (coendBifunctor.ι tensor (D.obj k) G j ≫ ·) (hm k) }

/-- Separate colimit preservation in the second argument at arbitrary size `{w₂, w₁}`. -/
theorem preservesColimitsOfSize_coendBifunctor_obj (tensor : A ⥤ B ⥤ C) (F : J ⥤ A)
    [HasColimitsOfSize.{w₂, w₁} B]
    [∀ a : A, PreservesColimitsOfSize.{w₂, w₁} (tensor.obj a)] :
    PreservesColimitsOfSize.{w₂, w₁} ((coendBifunctor tensor).obj F) :=
  ⟨fun {_ _} ↦ preservesColimitsOfShape_coendBifunctor_obj tensor F⟩

/-- Separate colimit preservation in the first argument at arbitrary size `{w₂, w₁}`. -/
theorem preservesColimitsOfSize_coendBifunctor_flip_obj (tensor : A ⥤ B ⥤ C) (G : Jᵒᵖ ⥤ B)
    [HasColimitsOfSize.{w₂, w₁} A]
    [∀ b : B, PreservesColimitsOfSize.{w₂, w₁} (tensor.flip.obj b)] :
    PreservesColimitsOfSize.{w₂, w₁} ((coendBifunctor tensor).flip.obj G) :=
  ⟨fun {_ _} ↦ preservesColimitsOfShape_coendBifunctor_flip_obj tensor G⟩

end SeparateColimitPreservation

section ColimitPreservationHelpers

variable {X : Type*} [Category* X] {C : Type*} [Category* C]

private noncomputable def pushoutDescOfPreserves (T : X ⥤ C)
    {W A B : X} {f : W ⟶ A} {g : W ⟶ B} [HasPushout f g]
    [PreservesColimit (span f g) T]
    {E : C} (hL : T.obj A ⟶ E) (hR : T.obj B ⟶ E)
    (w : T.map f ≫ hL = T.map g ≫ hR) : T.obj (pushout f g) ⟶ E :=
  PushoutCocone.IsColimit.desc
    (isColimitPushoutCoconeMapOfIsColimit T _ (pushoutIsPushout f g)) hL hR w

private theorem map_inl_pushoutDescOfPreserves (T : X ⥤ C)
    {W A B : X} {f : W ⟶ A} {g : W ⟶ B} [HasPushout f g]
    [PreservesColimit (span f g) T]
    {E : C} (hL : T.obj A ⟶ E) (hR : T.obj B ⟶ E)
    (w : T.map f ≫ hL = T.map g ≫ hR) :
    T.map (pushout.inl f g) ≫ pushoutDescOfPreserves T hL hR w = hL :=
  PushoutCocone.IsColimit.inl_desc
    (isColimitPushoutCoconeMapOfIsColimit T _ (pushoutIsPushout f g)) hL hR w

private theorem map_inr_pushoutDescOfPreserves (T : X ⥤ C)
    {W A B : X} {f : W ⟶ A} {g : W ⟶ B} [HasPushout f g]
    [PreservesColimit (span f g) T]
    {E : C} (hL : T.obj A ⟶ E) (hR : T.obj B ⟶ E)
    (w : T.map f ≫ hL = T.map g ≫ hR) :
    T.map (pushout.inr f g) ≫ pushoutDescOfPreserves T hL hR w = hR :=
  PushoutCocone.IsColimit.inr_desc
    (isColimitPushoutCoconeMapOfIsColimit T _ (pushoutIsPushout f g)) hL hR w

private theorem pushoutHomExtOfPreserves (T : X ⥤ C)
    {W A B : X} {f : W ⟶ A} {g : W ⟶ B} [HasPushout f g]
    [PreservesColimit (span f g) T]
    {E : C} {φ ψ : T.obj (pushout f g) ⟶ E}
    (hL : T.map (pushout.inl f g) ≫ φ = T.map (pushout.inl f g) ≫ ψ)
    (hR : T.map (pushout.inr f g) ≫ φ = T.map (pushout.inr f g) ≫ ψ) : φ = ψ :=
  PushoutCocone.IsColimit.hom_ext
    (isColimitPushoutCoconeMapOfIsColimit T _ (pushoutIsPushout f g)) hL hR

private noncomputable def colimitDescOfPreserves (T : X ⥤ C)
    {I : Type*} [Category* I] (D : I ⥤ X) [HasColimit D] [PreservesColimit D T]
    {E : C} (h : ∀ a : I, T.obj (D.obj a) ⟶ E)
    (hw : ∀ ⦃a b : I⦄ (u : a ⟶ b), T.map (D.map u) ≫ h b = h a) :
    T.obj (colimit D) ⟶ E :=
  (isColimitOfPreserves T (colimit.isColimit D)).desc
    { pt := E
      ι :=
        { app := h
          naturality := fun {_ _} u ↦ (hw u).trans (Category.comp_id _).symm } }

private theorem map_ι_colimitDescOfPreserves (T : X ⥤ C)
    {I : Type*} [Category* I] (D : I ⥤ X) [HasColimit D] [PreservesColimit D T]
    {E : C} (h : ∀ a : I, T.obj (D.obj a) ⟶ E)
    (hw : ∀ ⦃a b : I⦄ (u : a ⟶ b), T.map (D.map u) ≫ h b = h a) (a : I) :
    T.map (colimit.ι D a) ≫ colimitDescOfPreserves T D h hw = h a :=
  (isColimitOfPreserves T (colimit.isColimit D)).fac _ a

private theorem colimitHomExtOfPreserves (T : X ⥤ C)
    {I : Type*} [Category* I] (D : I ⥤ X) [HasColimit D] [PreservesColimit D T]
    {E : C} {φ ψ : T.obj (colimit D) ⟶ E}
    (h : ∀ a : I, T.map (colimit.ι D a) ≫ φ = T.map (colimit.ι D a) ≫ ψ) : φ = ψ :=
  (isColimitOfPreserves T (colimit.isColimit D)).hom_ext h

end ColimitPreservationHelpers

section PushoutProductLifting

variable {J : Type u} [Category.{v} J]
variable {A : Type wA} [Category.{zA} A]
variable {B : Type wB} [Category.{zB} B]
variable {C : Type wC} [Category.{zC} C]

section PartialCoendLift

variable (R : ReedyCategory J) (tensor : A ⥤ B ⥤ C)
variable [HasColimitsOfSize.{max u v, max u v} C]
variable {F F' : J ⥤ A} {G G' : Jᵒᵖ ⥤ B} (f : F ⟶ F') (g : G ⟶ G')
variable (P : (coendBifunctor tensor).PushoutObjObj f g)
variable {X Y : C} (p : X ⟶ Y) (top : P.pt ⟶ X)
variable (bot : ((coendBifunctor tensor).obj F').obj G' ⟶ Y)

private noncomputable def α₁ (j : J) : (tensor.obj (F'.obj j)).obj (G.obj (Opposite.op j)) ⟶ X :=
  coendBifunctor.ι tensor F' G j ≫ P.inl ≫ top

private noncomputable def α₂ (j : J) : (tensor.obj (F.obj j)).obj (G'.obj (Opposite.op j)) ⟶ X :=
  coendBifunctor.ι tensor F G' j ≫ P.inr ≫ top

private noncomputable def β (j : J) : (tensor.obj (F'.obj j)).obj (G'.obj (Opposite.op j)) ⟶ Y :=
  coendBifunctor.ι tensor F' G' j ≫ bot

private structure PartialCoendLift where
  dom : ObjectProperty J
  lower : ∀ ⦃x y : J⦄, reedyStep R.left R.right x y → dom y → dom x
  val : ∀ (x : J), dom x → ((tensor.obj (F'.obj x)).obj (G'.obj (Opposite.op x)) ⟶ X)
  comp_f : ∀ (x : J) (hx : dom x),
    (tensor.map (f.app x)).app (G'.obj (Opposite.op x)) ≫ val x hx = α₂ tensor f g P top x
  comp_g : ∀ (x : J) (hx : dom x),
    (tensor.obj (F'.obj x)).map (g.app (Opposite.op x)) ≫ val x hx = α₁ tensor f g P top x
  comp_p : ∀ (x : J) (hx : dom x),
    val x hx ≫ p = β tensor bot x
  cowedge : ∀ ⦃x y : J⦄ (u : x ⟶ y) (hx : dom x) (hy : dom y),
    (tensor.obj (F'.obj x)).map (G'.map u.op) ≫ val x hx =
      (tensor.map (F'.map u)).app (G'.obj (Opposite.op y)) ≫ val y hy

namespace PartialCoendLift

variable {R tensor f g P p top bot}

private def Le (s t : PartialCoendLift R tensor f g P p top bot) : Prop :=
  ∃ h : ∀ x, s.dom x → t.dom x, ∀ x (hx : s.dom x), s.val x hx = t.val x (h x hx)

private theorem Le.trans {s t u : PartialCoendLift R tensor f g P p top bot}
    (hst : Le s t) (htu : Le t u) : Le s u :=
  ⟨fun x hx ↦ htu.1 x (hst.1 x hx), fun x hx ↦ (hst.2 x hx).trans (htu.2 x (hst.1 x hx))⟩

private theorem exists_maximal :
    ∃ s : PartialCoendLift R tensor f g P p top bot,
      ∀ t, Le s t → ∀ x, t.dom x → s.dom x := by
  classical
  let : Preorder (PartialCoendLift R tensor f g P p top bot) :=
    { le := Le
      le_refl := fun _ ↦ ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩
      le_trans := fun _ _ _ h k ↦ Le.trans h k }
  have : Nonempty (PartialCoendLift R tensor f g P p top bot) :=
    ⟨{ dom := ⊥
       lower := fun {_ _} _ hy ↦ False.elim hy
       val := fun _ hx ↦ False.elim hx
       comp_f := fun _ hx ↦ False.elim hx
       comp_g := fun _ hx ↦ False.elim hx
       comp_p := fun _ hx ↦ False.elim hx
       cowedge := fun {_ _} _ hx _ ↦ False.elim hx }⟩
  have upper : ∀ c : Set (PartialCoendLift R tensor f g P p top bot),
      IsChain (· ≤ ·) c → c.Nonempty → ∃ ub, ∀ s ∈ c, s ≤ ub := by
    intro c hc _
    let domU : ObjectProperty J := fun x ↦ ∃ s ∈ c, s.dom x
    let appU : ∀ x, domU x → ((tensor.obj (F'.obj x)).obj (G'.obj (Opposite.op x)) ⟶ X) :=
      fun x hx ↦ (Classical.choose hx).val x (Classical.choose_spec hx).2
    have app_eq : ∀ s ∈ c, ∀ x (hx : s.dom x) (hu : domU x), appU x hu = s.val x hx := by
      intro s hs x hx hu
      set t := Classical.choose hu
      have ht : t ∈ c ∧ t.dom x := Classical.choose_spec hu
      change t.val x ht.2 = s.val x hx
      rcases hc.total ht.1 hs with e | e
      · exact e.2 x ht.2
      · exact (e.2 x hx).symm
    let u : PartialCoendLift R tensor f g P p top bot :=
      { dom := domU
        lower := fun {_ _} hstep ⟨s, hs, hy⟩ ↦ ⟨s, hs, s.lower hstep hy⟩
        val := appU
        comp_f := fun x hu ↦ by
          rcases hu with ⟨s, hs, hx⟩
          rw [app_eq s hs x hx ⟨s, hs, hx⟩, s.comp_f x hx]
        comp_g := fun x hu ↦ by
          rcases hu with ⟨s, hs, hx⟩
          rw [app_eq s hs x hx ⟨s, hs, hx⟩, s.comp_g x hx]
        comp_p := fun x hu ↦ by
          rcases hu with ⟨s, hs, hx⟩
          rw [app_eq s hs x hx ⟨s, hs, hx⟩, s.comp_p x hx]
        cowedge := fun {x y} u hx hy ↦ by
          rcases hx with ⟨sx, hsx, hxx⟩
          rcases hy with ⟨sy, hsy, hyy⟩
          rcases hc.total hsx hsy with e | e
          · rw [app_eq sy hsy x (e.1 x hxx) _, app_eq sy hsy y hyy _, sy.cowedge u]
          · rw [app_eq sx hsx x hxx _, app_eq sx hsx y (e.1 y hyy) _, sx.cowedge u] }
    exact ⟨u, fun s hs ↦ ⟨fun x hx ↦ ⟨s, hs, hx⟩, fun x hx ↦ (app_eq s hs x hx _).symm⟩⟩
  obtain ⟨s, hmax⟩ := exists_maximal_of_nonempty_chains_bounded upper (fun h k ↦ Le.trans h k)
  exact ⟨s, fun t ht ↦ (hmax t ht).1⟩

end PartialCoendLift

end PartialCoendLift

variable [HasColimitsOfSize.{v, max u v} A] [HasColimitsOfSize.{v, max u v} B]
variable [HasPushouts A] [HasPushouts B] [HasPushouts C]
variable [HasColimitsOfSize.{max u v, max u v} C]

set_option backward.isDefEq.respectTransparency false in
/-- Unified Reedy lifting criterion for the coend pushout-product: if for every `j : J`,
the pointwise pushout-product of `relativeLatchingMap f R j` and
`relativeLatchingMap g R.op (Opposite.op j)` lifts on the left against `p`, then the coend
pushout-product `P.ι` lifts on the left against `p`. -/
theorem hasLiftingProperty_coendPushoutProduct
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms)
    (tensor : A ⥤ B ⥤ C)
    [∀ a : A, PreservesColimitsOfSize.{v, max u v} (tensor.obj a)]
    [∀ b : B, PreservesColimitsOfSize.{v, max u v} (tensor.flip.obj b)]
    [∀ a : A, PreservesColimitsOfShape WalkingSpan (tensor.obj a)]
    [∀ b : B, PreservesColimitsOfShape WalkingSpan (tensor.flip.obj b)]
    {F F' : J ⥤ A} {G G' : Jᵒᵖ ⥤ B} (f : F ⟶ F') (g : G ⟶ G')
    (P : (coendBifunctor tensor).PushoutObjObj f g)
    {X Y : C} (p : X ⟶ Y)
    (hLift : ∀ j : J,
      HasLiftingProperty
        (Functor.PushoutObjObj.ofHasPushout tensor
          (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j))).ι p) :
    HasLiftingProperty P.ι p := by
  classical
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have hα_compat : ∀ j : J,
      (tensor.map (f.app j)).app (G.obj (Opposite.op j)) ≫ α₁ tensor f g P top j =
        (tensor.obj (F.obj j)).map (g.app (Opposite.op j)) ≫ α₂ tensor f g P top j := by
    intro j
    dsimp only [α₁, α₂]
    rw [← Category.assoc, ← coend_ι_mapLeft, Category.assoc,
      ← Category.assoc _ P.inl top, P.isPushout.w, Category.assoc, ← Category.assoc,
      coend_ι_mapRight, Category.assoc]
  have hα₁_p : ∀ j : J,
      α₁ tensor f g P top j ≫ p =
        (tensor.obj (F'.obj j)).map (g.app (Opposite.op j)) ≫ β tensor bot j := by
    intro j
    dsimp only [α₁, β]
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc P.inl P.ι bot, P.inl_ι,
      ← Category.assoc, coend_ι_mapRight, Category.assoc]
  have hα₂_p : ∀ j : J,
      α₂ tensor f g P top j ≫ p =
        (tensor.map (f.app j)).app (G'.obj (Opposite.op j)) ≫ β tensor bot j := by
    intro j
    dsimp only [α₂, β]
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc P.inr P.ι bot, P.inr_ι,
      ← Category.assoc, coend_ι_mapLeft, Category.assoc]
  have hα₁_cowedge : ∀ {x y : J} (u : x ⟶ y),
      (tensor.obj (F'.obj x)).map (G.map u.op) ≫ α₁ tensor f g P top x =
        (tensor.map (F'.map u)).app (G.obj (Opposite.op y)) ≫ α₁ tensor f g P top y := by
    intro x y u
    dsimp only [α₁]
    rw [← Category.assoc, coend_condition tensor F' G u, Category.assoc]
  have hα₂_cowedge : ∀ {x y : J} (u : x ⟶ y),
      (tensor.obj (F.obj x)).map (G'.map u.op) ≫ α₂ tensor f g P top x =
        (tensor.map (F.map u)).app (G'.obj (Opposite.op y)) ≫ α₂ tensor f g P top y := by
    intro x y u
    dsimp only [α₂]
    rw [← Category.assoc, coend_condition tensor F G' u, Category.assoc]
  have hβ_cowedge : ∀ {x y : J} (u : x ⟶ y),
      (tensor.obj (F'.obj x)).map (G'.map u.op) ≫ β tensor bot x =
        (tensor.map (F'.map u)).app (G'.obj (Opposite.op y)) ≫ β tensor bot y := by
    intro x y u
    dsimp only [β]
    rw [← Category.assoc, coend_condition tensor F' G' u, Category.assoc]
  obtain ⟨s, hmax⟩ := PartialCoendLift.exists_maximal (R := R) (tensor := tensor)
    (f := f) (g := g) (P := P) (p := p) (top := top) (bot := bot)
  have all : ∀ x : J, s.dom x := by
    intro x0
    by_contra hx0
    obtain ⟨j, hj, hmin⟩ := R.wellFounded_step.has_min {x | ¬ s.dom x} ⟨x0, hx0⟩
    have hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → s.dom x := by
      intro x hstep
      by_contra hxn
      exact hmin x hxn hstep
    have hdom_a : ∀ a : (R.latchingObjects j).FullSubcategory, s.dom a.obj.left.obj :=
      fun a ↦ hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)
    have hdom_b : ∀ b : (R.op.latchingObjects (Opposite.op j)).FullSubcategory,
        s.dom b.obj.left.obj.unop := fun b ↦
      hpred (reedyStep_iff.2 ⟨fun eq ↦ b.property (congrArg Opposite.op eq),
        Or.inr ⟨b.obj.hom.hom.unop, b.obj.hom.property⟩⟩)
    -- Step 1: construct `ψ₁ : (tensor.obj (F'.obj j)).obj (pushout lG iG) ⟶ X`.
    let lG := latchingMap G R.op (Opposite.op j)
    let iG := rightSieveColimitMap g (R.op.latchingObjects (Opposite.op j))
    let lF := latchingMap F R j
    let iF := rightSieveColimitMap f (R.latchingObjects j)
    let ψ₁R : (tensor.obj (F'.obj j)).obj (colimit (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j)))) ⟶ X :=
      colimitDescOfPreserves (tensor.obj (F'.obj j)) (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j)))
        (fun b ↦ (tensor.map (F'.map b.obj.hom.hom.unop)).app (G'.obj b.obj.left.obj) ≫
          s.val b.obj.left.obj.unop (hdom_b b))
        (by
          intro b₁ b₂ u
          change (tensor.obj (F'.obj j)).map (G'.map u.hom.left.hom) ≫
              (tensor.map (F'.map b₂.obj.hom.hom.unop)).app (G'.obj b₂.obj.left.obj) ≫
              s.val b₂.obj.left.obj.unop (hdom_b b₂) =
            (tensor.map (F'.map b₁.obj.hom.hom.unop)).app (G'.obj b₁.obj.left.obj) ≫
              s.val b₁.obj.left.obj.unop (hdom_b b₁)
          rw [← Category.assoc,
            (tensor.map (F'.map b₂.obj.hom.hom.unop)).naturality (G'.map u.hom.left.hom),
            Category.assoc]
          have hw : b₂.obj.hom.hom.unop ≫ u.hom.left.hom.unop = b₁.obj.hom.hom.unop := by
            have h0 := congrArg (fun t : b₁.obj.left ⟶ _ ↦ t.hom.unop) (Over.w u.hom)
            change (u.hom.left.hom ≫ b₂.obj.hom.hom).unop = b₁.obj.hom.hom.unop at h0
            simpa only [unop_comp] using h0
          have hcw := s.cowedge u.hom.left.hom.unop (hdom_b b₂) (hdom_b b₁)
          change (tensor.obj (F'.obj b₂.obj.left.obj.unop)).map (G'.map u.hom.left.hom) ≫
              s.val b₂.obj.left.obj.unop (hdom_b b₂) =
            (tensor.map (F'.map u.hom.left.hom.unop)).app (G'.obj b₁.obj.left.obj) ≫
              s.val b₁.obj.left.obj.unop (hdom_b b₁) at hcw
          rw [hcw, ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp, ← F'.map_comp, hw])
    have hψ₁R_ι : ∀ b : (R.op.latchingObjects (Opposite.op j)).FullSubcategory,
        (tensor.obj (F'.obj j)).map (colimit.ι (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j))) b) ≫
          ψ₁R =
        (tensor.map (F'.map b.obj.hom.hom.unop)).app (G'.obj b.obj.left.obj) ≫
          s.val b.obj.left.obj.unop (hdom_b b) :=
      fun b ↦ map_ι_colimitDescOfPreserves (tensor.obj (F'.obj j)) _ _ _ b
    let ψ₁ : (tensor.obj (F'.obj j)).obj (pushout lG iG) ⟶ X :=
      pushoutDescOfPreserves (tensor.obj (F'.obj j)) (α₁ tensor f g P top j) ψ₁R (by
        apply colimitHomExtOfPreserves (tensor.obj (F'.obj j))
          (rightSieveDiagram G (R.op.latchingObjects (Opposite.op j)))
        intro b
        rw [← Category.assoc, ← Functor.map_comp, latchingMap_ι,
          ← Category.assoc, ← Functor.map_comp, rightSieveColimitMap_ι,
          Functor.map_comp, Category.assoc, hψ₁R_ι b, ← Category.assoc,
          (tensor.map (F'.map b.obj.hom.hom.unop)).naturality (g.app b.obj.left.obj),
          Category.assoc, s.comp_g b.obj.left.obj.unop (hdom_b b)]
        exact hα₁_cowedge b.obj.hom.hom.unop)
    have hψ₁_inl : (tensor.obj (F'.obj j)).map (pushout.inl lG iG) ≫ ψ₁ =
        α₁ tensor f g P top j :=
      map_inl_pushoutDescOfPreserves (tensor.obj (F'.obj j)) _ _ _
    have hψ₁_inr : (tensor.obj (F'.obj j)).map (pushout.inr lG iG) ≫ ψ₁ = ψ₁R :=
      map_inr_pushoutDescOfPreserves (tensor.obj (F'.obj j)) _ _ _
    -- Step 2: construct `ψ₂ : (tensor.obj (pushout lF iF)).obj (G'.obj (Opposite.op j)) ⟶ X`.
    let ψ₂R : (tensor.obj (colimit (rightSieveDiagram F' (R.latchingObjects j)))).obj (G'.obj (Opposite.op j)) ⟶ X :=
      colimitDescOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) (rightSieveDiagram F' (R.latchingObjects j))
        (fun a ↦ (tensor.obj (F'.obj a.obj.left.obj)).map (G'.map a.obj.hom.hom.op) ≫
          s.val a.obj.left.obj (hdom_a a))
        (by
          intro a₁ a₂ u
          change (tensor.map (F'.map u.hom.left.hom)).app (G'.obj (Opposite.op j)) ≫
              (tensor.obj (F'.obj a₂.obj.left.obj)).map (G'.map a₂.obj.hom.hom.op) ≫
              s.val a₂.obj.left.obj (hdom_a a₂) =
            (tensor.obj (F'.obj a₁.obj.left.obj)).map (G'.map a₁.obj.hom.hom.op) ≫
              s.val a₁.obj.left.obj (hdom_a a₁)
          rw [← Category.assoc,
            ← (tensor.map (F'.map u.hom.left.hom)).naturality (G'.map a₂.obj.hom.hom.op),
            Category.assoc, ← s.cowedge u.hom.left.hom (hdom_a a₁) (hdom_a a₂),
            ← Category.assoc, ← Functor.map_comp, ← G'.map_comp]
          have hw : a₂.obj.hom.hom.op ≫ u.hom.left.hom.op = a₁.obj.hom.hom.op := by
            have h0 := congrArg (fun t : a₁.obj.left ⟶ _ ↦ t.hom.op) (Over.w u.hom)
            change (u.hom.left.hom ≫ a₂.obj.hom.hom).op = a₁.obj.hom.hom.op at h0
            simpa only [op_comp] using h0
          rw [hw])
    have hψ₂R_ι : ∀ a : (R.latchingObjects j).FullSubcategory,
        (tensor.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j)) a)).app (G'.obj (Opposite.op j)) ≫
          ψ₂R =
        (tensor.obj (F'.obj a.obj.left.obj)).map (G'.map a.obj.hom.hom.op) ≫
          s.val a.obj.left.obj (hdom_a a) :=
      fun a ↦ map_ι_colimitDescOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) _ _ _ a
    let ψ₂ : (tensor.obj (pushout lF iF)).obj (G'.obj (Opposite.op j)) ⟶ X :=
      pushoutDescOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) (α₂ tensor f g P top j) ψ₂R (by
        apply colimitHomExtOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j)))
          (rightSieveDiagram F (R.latchingObjects j))
        intro a
        change (tensor.map (colimit.ι (rightSieveDiagram F (R.latchingObjects j)) a)).app (G'.obj (Opposite.op j)) ≫
            (tensor.map lF).app (G'.obj (Opposite.op j)) ≫ α₂ tensor f g P top j =
          (tensor.map (colimit.ι (rightSieveDiagram F (R.latchingObjects j)) a)).app (G'.obj (Opposite.op j)) ≫
            (tensor.map iF).app (G'.obj (Opposite.op j)) ≫ ψ₂R
        rw [← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp, latchingMap_ι,
          ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp, rightSieveColimitMap_ι,
          tensor.map_comp, NatTrans.comp_app, Category.assoc, hψ₂R_ι a,
          ← Category.assoc, ← (tensor.map (f.app a.obj.left.obj)).naturality (G'.map a.obj.hom.hom.op),
          Category.assoc, s.comp_f a.obj.left.obj (hdom_a a)]
        exact (hα₂_cowedge a.obj.hom.hom).symm)
    have hψ₂_inl : (tensor.map (pushout.inl lF iF)).app (G'.obj (Opposite.op j)) ≫ ψ₂ =
        α₂ tensor f g P top j :=
      map_inl_pushoutDescOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) _ _ _
    have hψ₂_inr : (tensor.map (pushout.inr lF iF)).app (G'.obj (Opposite.op j)) ≫ ψ₂ = ψ₂R :=
      map_inr_pushoutDescOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) _ _ _
    -- Step 3: glue `ψ₁` and `ψ₂` into `topQ : Q.pt ⟶ X` on the pointwise pushout-product `Q`.
    let Q := Functor.PushoutObjObj.ofHasPushout tensor
      (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j))
    have hψ_compat :
        (tensor.map (relativeLatchingMap f R j)).app (pushout lG iG) ≫ ψ₁ =
          (tensor.obj (pushout lF iF)).map (relativeLatchingMap g R.op (Opposite.op j)) ≫ ψ₂ := by
      apply pushoutHomExtOfPreserves (tensor.flip.obj (pushout lG iG)) (f := lF) (g := iF)
      · -- Corner `(F j, pushout lG iG)`
        apply pushoutHomExtOfPreserves (tensor.obj (F.obj j)) (f := lG) (g := iG)
        · -- Subcorner `(F j, G Opposite.op j)`
          change (tensor.obj (F.obj j)).map (pushout.inl lG iG) ≫
              (tensor.map (pushout.inl lF iF)).app (pushout lG iG) ≫
              (tensor.map (relativeLatchingMap f R j)).app (pushout lG iG) ≫ ψ₁ =
            (tensor.obj (F.obj j)).map (pushout.inl lG iG) ≫
              (tensor.map (pushout.inl lF iF)).app (pushout lG iG) ≫
              (tensor.obj (pushout lF iF)).map (relativeLatchingMap g R.op (Opposite.op j)) ≫ ψ₂
          rw [← Category.assoc _ ((tensor.map (relativeLatchingMap f R j)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, relativeLatchingMap, pushout.inl_desc,
            ← Category.assoc, (tensor.map (f.app j)).naturality (pushout.inl lG iG),
            Category.assoc, hψ₁_inl,
            ← Category.assoc, (tensor.map (pushout.inl lF iF)).naturality (pushout.inl lG iG),
            Category.assoc,
            ← Category.assoc ((tensor.obj (pushout lF iF)).map (pushout.inl lG iG)),
            ← CategoryTheory.Functor.map_comp, relativeLatchingMap, pushout.inl_desc,
            ← Category.assoc, ← (tensor.map (pushout.inl lF iF)).naturality (g.app (Opposite.op j)),
            Category.assoc, hψ₂_inl]
          exact hα_compat j
        · -- Subcorner `(F j, L_j G')`
          apply colimitHomExtOfPreserves (tensor.obj (F.obj j))
            (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j)))
          intro b
          change (tensor.obj (F.obj j)).map (colimit.ι (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j))) b) ≫
              (tensor.obj (F.obj j)).map (pushout.inr lG iG) ≫
              (tensor.map (pushout.inl lF iF)).app (pushout lG iG) ≫
              (tensor.map (relativeLatchingMap f R j)).app (pushout lG iG) ≫ ψ₁ =
            (tensor.obj (F.obj j)).map (colimit.ι (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j))) b) ≫
              (tensor.obj (F.obj j)).map (pushout.inr lG iG) ≫
              (tensor.map (pushout.inl lF iF)).app (pushout lG iG) ≫
              (tensor.obj (pushout lF iF)).map (relativeLatchingMap g R.op (Opposite.op j)) ≫ ψ₂
          rw [← Category.assoc ((tensor.map (pushout.inl lF iF)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, relativeLatchingMap, pushout.inl_desc,
            ← Category.assoc ((tensor.obj (F.obj j)).map (pushout.inr lG iG)),
            (tensor.map (f.app j)).naturality (pushout.inr lG iG),
            Category.assoc, hψ₁_inr,
            ← Category.assoc, (tensor.map (f.app j)).naturality (colimit.ι _ b),
            Category.assoc, hψ₁R_ι b, ← Category.assoc]
          change ((tensor.map (f.app j)).app (G'.obj b.obj.left.obj) ≫
              (tensor.map (F'.map b.obj.hom.hom.unop)).app (G'.obj b.obj.left.obj)) ≫ _ = _
          rw [← NatTrans.comp_app, ← tensor.map_comp,
            ← f.naturality b.obj.hom.hom.unop, tensor.map_comp, NatTrans.comp_app,
            Category.assoc, s.comp_f b.obj.left.obj.unop (hdom_b b),
            ← Category.assoc ((tensor.obj (F.obj j)).map (pushout.inr lG iG)),
            (tensor.map (pushout.inl lF iF)).naturality (pushout.inr lG iG),
            Category.assoc, ← Category.assoc ((tensor.obj (pushout lF iF)).map (pushout.inr lG iG)),
            ← CategoryTheory.Functor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc ((tensor.obj (F.obj j)).map (colimit.ι _ b)),
            (tensor.map (pushout.inl lF iF)).naturality (colimit.ι _ b),
            Category.assoc, ← Category.assoc ((tensor.obj (pushout lF iF)).map (colimit.ι _ b)),
            ← CategoryTheory.Functor.map_comp, latchingMap_ι, ← Category.assoc]
          change _ = ((tensor.map (pushout.inl lF iF)).app (G'.obj b.obj.left.obj) ≫
              (tensor.obj (pushout lF iF)).map (G'.map b.obj.hom.hom)) ≫ ψ₂
          rw [← (tensor.map (pushout.inl lF iF)).naturality (G'.map b.obj.hom.hom),
            Category.assoc, hψ₂_inl]
          exact (hα₂_cowedge b.obj.hom.hom.unop).symm
      · -- Corner `(L_j F', pushout lG iG)`
        apply colimitHomExtOfPreserves (tensor.flip.obj (pushout lG iG))
          (rightSieveDiagram F' (R.latchingObjects j))
        intro a
        apply pushoutHomExtOfPreserves (tensor.obj (F'.obj a.obj.left.obj)) (f := lG) (g := iG)
        · -- Subcorner `(L_j F', G Opposite.op j)`
          change (tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inl lG iG) ≫
              (tensor.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j)) a)).app (pushout lG iG) ≫
              (tensor.map (pushout.inr lF iF)).app (pushout lG iG) ≫
              (tensor.map (relativeLatchingMap f R j)).app (pushout lG iG) ≫ ψ₁ =
            (tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inl lG iG) ≫
              (tensor.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j)) a)).app (pushout lG iG) ≫
              (tensor.map (pushout.inr lF iF)).app (pushout lG iG) ≫
              (tensor.obj (pushout lF iF)).map (relativeLatchingMap g R.op (Opposite.op j)) ≫ ψ₂
          rw [← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc ((tensor.map (colimit.ι _ a)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, latchingMap_ι,
            ← Category.assoc, (tensor.map (F'.map a.obj.hom.hom)).naturality (pushout.inl lG iG),
            Category.assoc, hψ₁_inl,
            ← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
            ← (tensor.map (pushout.inr lF iF)).naturality (relativeLatchingMap g R.op (Opposite.op j)),
            Category.assoc, hψ₂_inr,
            ← Category.assoc ((tensor.map (colimit.ι _ a)).app _),
            ← (tensor.map (colimit.ι _ a)).naturality (relativeLatchingMap g R.op (Opposite.op j)),
            Category.assoc, hψ₂R_ι a, ← Category.assoc]
          change _ = ((tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inl lG iG) ≫
              (tensor.obj (F'.obj a.obj.left.obj)).map (relativeLatchingMap g R.op (Opposite.op j))) ≫ _
          rw [← CategoryTheory.Functor.map_comp, relativeLatchingMap, pushout.inl_desc,
            ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            ← g.naturality a.obj.hom.hom.op, CategoryTheory.Functor.map_comp, Category.assoc,
            s.comp_g a.obj.left.obj (hdom_a a)]
          exact (hα₁_cowedge a.obj.hom.hom).symm
        · -- Subcorner `(L_j F', L_j G')`
          apply colimitHomExtOfPreserves (tensor.obj (F'.obj a.obj.left.obj))
            (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j)))
          intro b
          change (tensor.obj (F'.obj a.obj.left.obj)).map (colimit.ι (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j))) b) ≫
              (tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inr lG iG) ≫
              (tensor.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j)) a)).app (pushout lG iG) ≫
              (tensor.map (pushout.inr lF iF)).app (pushout lG iG) ≫
              (tensor.map (relativeLatchingMap f R j)).app (pushout lG iG) ≫ ψ₁ =
            (tensor.obj (F'.obj a.obj.left.obj)).map (colimit.ι (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j))) b) ≫
              (tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inr lG iG) ≫
              (tensor.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j)) a)).app (pushout lG iG) ≫
              (tensor.map (pushout.inr lF iF)).app (pushout lG iG) ≫
              (tensor.obj (pushout lF iF)).map (relativeLatchingMap g R.op (Opposite.op j)) ≫ ψ₂
          rw [← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc ((tensor.map (colimit.ι _ a)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, latchingMap_ι,
            ← Category.assoc ((tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inr lG iG)),
            (tensor.map (F'.map a.obj.hom.hom)).naturality (pushout.inr lG iG),
            Category.assoc, hψ₁_inr,
            ← Category.assoc, (tensor.map (F'.map a.obj.hom.hom)).naturality (colimit.ι _ b),
            Category.assoc, hψ₁R_ι b, ← Category.assoc]
          change ((tensor.map (F'.map a.obj.hom.hom)).app (G'.obj b.obj.left.obj) ≫
              (tensor.map (F'.map b.obj.hom.hom.unop)).app (G'.obj b.obj.left.obj)) ≫ _ = _
          rw [← NatTrans.comp_app, ← tensor.map_comp, ← F'.map_comp,
            ← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
            ← (tensor.map (pushout.inr lF iF)).naturality (relativeLatchingMap g R.op (Opposite.op j)),
            Category.assoc, hψ₂_inr,
            ← Category.assoc ((tensor.map (colimit.ι _ a)).app _),
            ← (tensor.map (colimit.ι _ a)).naturality (relativeLatchingMap g R.op (Opposite.op j)),
            Category.assoc, hψ₂R_ι a,
            ← Category.assoc ((tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inr lG iG))]
          change _ = _ ≫ ((tensor.obj (F'.obj a.obj.left.obj)).map (pushout.inr lG iG) ≫
              (tensor.obj (F'.obj a.obj.left.obj)).map (relativeLatchingMap g R.op (Opposite.op j))) ≫ _
          rw [← CategoryTheory.Functor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc, ← CategoryTheory.Functor.map_comp, latchingMap_ι,
            ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← G'.map_comp]
          exact (s.cowedge (a.obj.hom.hom ≫ b.obj.hom.hom.unop) (hdom_a a) (hdom_b b)).symm
    let topQ : Q.pt ⟶ X := Q.isPushout.desc ψ₁ ψ₂ hψ_compat
    have htopQ_inl : Q.inl ≫ topQ = ψ₁ := Q.isPushout.inl_desc ψ₁ ψ₂ hψ_compat
    have htopQ_inr : Q.inr ≫ topQ = ψ₂ := Q.isPushout.inr_desc ψ₁ ψ₂ hψ_compat
    have hsqQ : CommSq topQ Q.ι p (β tensor bot j) := ⟨by
      apply Q.hom_ext
      · rw [← Category.assoc, htopQ_inl, Q.inl_ι_assoc]
        apply pushoutHomExtOfPreserves (tensor.obj (F'.obj j)) (f := lG) (g := iG)
        · rw [← Category.assoc, hψ₁_inl, hα₁_p j, ← Category.assoc, ← Functor.map_comp,
            relativeLatchingMap, pushout.inl_desc]
        · apply colimitHomExtOfPreserves (tensor.obj (F'.obj j))
            (rightSieveDiagram G' (R.op.latchingObjects (Opposite.op j)))
          intro b
          rw [← Category.assoc ((tensor.obj (F'.obj j)).map (pushout.inr lG iG)), hψ₁_inr,
            ← Category.assoc, hψ₁R_ι b, Category.assoc, s.comp_p b.obj.left.obj.unop (hdom_b b),
            ← Category.assoc ((tensor.obj (F'.obj j)).map (pushout.inr lG iG)),
            ← Functor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc, ← Functor.map_comp, latchingMap_ι]
          exact (hβ_cowedge b.obj.hom.hom.unop).symm
      · rw [← Category.assoc, htopQ_inr, Q.inr_ι_assoc]
        apply pushoutHomExtOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j))) (f := lF) (g := iF)
        · change (tensor.map (pushout.inl lF iF)).app (G'.obj (Opposite.op j)) ≫ ψ₂ ≫ p =
            (tensor.map (pushout.inl lF iF)).app (G'.obj (Opposite.op j)) ≫
              (tensor.map (relativeLatchingMap f R j)).app (G'.obj (Opposite.op j)) ≫ β tensor bot j
          rw [← Category.assoc, hψ₂_inl, hα₂_p j, ← Category.assoc, ← NatTrans.comp_app,
            ← tensor.map_comp, relativeLatchingMap, pushout.inl_desc]
        · apply colimitHomExtOfPreserves (tensor.flip.obj (G'.obj (Opposite.op j)))
            (rightSieveDiagram F' (R.latchingObjects j))
          intro a
          change (tensor.map (colimit.ι _ a)).app (G'.obj (Opposite.op j)) ≫
              (tensor.map (pushout.inr lF iF)).app (G'.obj (Opposite.op j)) ≫ ψ₂ ≫ p =
            (tensor.map (colimit.ι _ a)).app (G'.obj (Opposite.op j)) ≫
              (tensor.map (pushout.inr lF iF)).app (G'.obj (Opposite.op j)) ≫
              (tensor.map (relativeLatchingMap f R j)).app (G'.obj (Opposite.op j)) ≫ β tensor bot j
          rw [← Category.assoc ((tensor.map (pushout.inr lF iF)).app _), hψ₂_inr,
            ← Category.assoc, hψ₂R_ι a, Category.assoc, s.comp_p a.obj.left.obj (hdom_a a),
            ← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
            ← NatTrans.comp_app, ← tensor.map_comp, relativeLatchingMap, pushout.inr_desc,
            ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp, latchingMap_ι]
          exact hβ_cowedge a.obj.hom.hom⟩
    -- Step 4: lift against `p` at stage `j` to get `dj`.
    obtain ⟨⟨hl⟩⟩ := (hLift j).sq_hasLift hsqQ
    let dj : (tensor.obj (F'.obj j)).obj (G'.obj (Opposite.op j)) ⟶ X := hl.l
    have hdj_p : dj ≫ p = β tensor bot j := hl.fac_right
    have hdj_g : (tensor.obj (F'.obj j)).map (g.app (Opposite.op j)) ≫ dj = α₁ tensor f g P top j := by
      have h1 : (tensor.obj (F'.obj j)).map (pushout.inl lG iG) ≫ Q.inl ≫ Q.ι ≫ dj =
          (tensor.obj (F'.obj j)).map (pushout.inl lG iG) ≫ Q.inl ≫ topQ := by
        rw [hl.fac_left]
      rw [Q.inl_ι_assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        htopQ_inl, hψ₁_inl] at h1
      dsimp only [relativeLatchingMap] at h1
      rw [pushout.inl_desc] at h1
      exact h1
    have hdj_f : (tensor.map (f.app j)).app (G'.obj (Opposite.op j)) ≫ dj = α₂ tensor f g P top j := by
      have h1 : (tensor.map (pushout.inl lF iF)).app (G'.obj (Opposite.op j)) ≫ Q.inr ≫ Q.ι ≫ dj =
          (tensor.map (pushout.inl lF iF)).app (G'.obj (Opposite.op j)) ≫ Q.inr ≫ topQ := by
        rw [hl.fac_left]
      rw [Q.inr_ι_assoc, ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp,
        htopQ_inr, hψ₂_inl] at h1
      dsimp only [relativeLatchingMap] at h1
      rw [pushout.inl_desc] at h1
      exact h1
    have hdj_out_left : ∀ {y : J} (hy : s.dom y) (l : j ⟶ y), R.left l →
        (tensor.obj (F'.obj j)).map (G'.map l.op) ≫ dj =
          (tensor.map (F'.map l)).app (G'.obj (Opposite.op y)) ≫ s.val y hy := by
      intro y hy l hl_mem
      let b : (R.op.latchingObjects (Opposite.op j)).FullSubcategory :=
        ⟨Over.mk ⟨l.op, hl_mem⟩, fun eq ↦ hj ((op_inj_iff _ _).1 eq ▸ hy)⟩
      have h1 : (tensor.obj (F'.obj j)).map (colimit.ι _ b) ≫
          (tensor.obj (F'.obj j)).map (pushout.inr lG iG) ≫ Q.inl ≫ Q.ι ≫ dj =
          (tensor.obj (F'.obj j)).map (colimit.ι _ b) ≫
          (tensor.obj (F'.obj j)).map (pushout.inr lG iG) ≫ Q.inl ≫ topQ := by
        rw [hl.fac_left]
      rw [Q.inl_ι_assoc, ← Category.assoc ((tensor.obj (F'.obj j)).map (pushout.inr lG iG)),
        ← CategoryTheory.Functor.map_comp] at h1
      dsimp only [relativeLatchingMap] at h1
      rw [pushout.inr_desc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, latchingMap_ι,
        htopQ_inl, hψ₁_inr, hψ₁R_ι b] at h1
      exact h1
    have hdj_in_right : ∀ {x : J} (hx : s.dom x) (r : x ⟶ j), R.right r →
        (tensor.obj (F'.obj x)).map (G'.map r.op) ≫ s.val x hx =
          (tensor.map (F'.map r)).app (G'.obj (Opposite.op j)) ≫ dj := by
      intro x hx r hr_mem
      let a : (R.latchingObjects j).FullSubcategory :=
        ⟨Over.mk ⟨r, hr_mem⟩, fun eq ↦ hj (eq ▸ hx)⟩
      have h1 : (tensor.map (colimit.ι _ a)).app (G'.obj (Opposite.op j)) ≫
          (tensor.map (pushout.inr lF iF)).app (G'.obj (Opposite.op j)) ≫ Q.inr ≫ Q.ι ≫ dj =
          (tensor.map (colimit.ι _ a)).app (G'.obj (Opposite.op j)) ≫
          (tensor.map (pushout.inr lF iF)).app (G'.obj (Opposite.op j)) ≫ Q.inr ≫ topQ := by
        rw [hl.fac_left]
      rw [Q.inr_ι_assoc, ← Category.assoc ((tensor.map (pushout.inr lF iF)).app _),
        ← NatTrans.comp_app, ← tensor.map_comp] at h1
      dsimp only [relativeLatchingMap] at h1
      rw [pushout.inr_desc, ← Category.assoc, ← NatTrans.comp_app, ← tensor.map_comp, latchingMap_ι,
        htopQ_inr, hψ₂_inr, hψ₂R_ι a] at h1
      exact h1.symm
    -- Step 5: extend `s` to `s.dom ∪ {j}` and contradict maximality of `s`.
    let dom' : ObjectProperty J := fun x ↦ s.dom x ∨ x = j
    let val' : ∀ x, dom' x → ((tensor.obj (F'.obj x)).obj (G'.obj (Opposite.op x)) ⟶ X) := fun x hx ↦
      if h : x = j then
        eqToHom (by subst h; rfl) ≫ dj
      else
        s.val x (hx.resolve_right h)
    have hval'_old : ∀ x (hx : s.dom x), val' x (Or.inl hx) = s.val x hx := by
      intro x hx
      have h : x ≠ j := fun eq ↦ hj (eq ▸ hx)
      dsimp only [val']
      rw [dite_eq_right h]
    have hval'_j : val' j (Or.inr rfl) = dj := by
      dsimp only [val']
      rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
    obtain ⟨hfacIn, hfacOut, hfacEndo⟩ :=
      factor_middle_dom hEndo s.lower hpred hj
    let t : PartialCoendLift R tensor f g P p top bot :=
      { dom := dom'
        lower := fun {_ _} hstep hy ↦ by
          rcases hy with hy | rfl
          · exact Or.inl (s.lower hstep hy)
          · exact Or.inl (hpred hstep)
        val := val'
        comp_f := fun x hx ↦ by
          rcases hx with hx | rfl
          · rw [hval'_old x hx, s.comp_f x hx]
          · rw [hval'_j, hdj_f]
        comp_g := fun x hx ↦ by
          rcases hx with hx | rfl
          · rw [hval'_old x hx, s.comp_g x hx]
          · rw [hval'_j, hdj_g]
        comp_p := fun x hx ↦ by
          rcases hx with hx | rfl
          · rw [hval'_old x hx, s.comp_p x hx]
          · rw [hval'_j, hdj_p]
        cowedge := fun {x y} u hx hy ↦ by
          rcases hx with hx | rfl <;> rcases hy with hy | rfl
          · rw [hval'_old x hx, hval'_old y hy, s.cowedge u hx hy]
          · rw [hval'_old x hx, hval'_j]
            obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
            have hm := hfacIn hx d
            rw [← d.fac, op_comp, G'.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
              s.cowedge d.i hx hm, ← Category.assoc,
              (tensor.map (F'.map d.i)).naturality (G'.map d.p.op), Category.assoc,
              hdj_in_right hm d.p d.hp, ← Category.assoc, ← NatTrans.comp_app,
              ← tensor.map_comp, ← F'.map_comp]
          · rw [hval'_j, hval'_old y hy]
            obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
            have hm := hfacOut hy d
            rw [← d.fac, op_comp, G'.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
              hdj_out_left hm d.i d.hi, ← Category.assoc,
              (tensor.map (F'.map d.i)).naturality (G'.map d.p.op), Category.assoc,
              s.cowedge d.p hm hy, ← Category.assoc, ← NatTrans.comp_app,
              ← tensor.map_comp, ← F'.map_comp]
          · rw [hval'_j]
            by_cases hu : u = 𝟙 _
            · subst hu
              simp only [op_id, G'.map_id, F'.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
            · obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
              have hm := hfacEndo hu d
              rw [← d.fac, op_comp, G'.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
                hdj_out_left hm d.i d.hi, ← Category.assoc,
                (tensor.map (F'.map d.i)).naturality (G'.map d.p.op), Category.assoc,
                hdj_in_right hm d.p d.hp, ← Category.assoc, ← NatTrans.comp_app,
                ← tensor.map_comp, ← F'.map_comp] }
    exact hj (hmax t ⟨fun _ hx ↦ Or.inl hx, fun x hx ↦ (hval'_old x hx).symm⟩ j (Or.inr rfl))
  -- Globalize `s` into a morphism `((coendBifunctor tensor).obj F').obj G' ⟶ X`.
  refine ⟨⟨coendBifunctor.desc tensor F' G' (fun j ↦ s.val j (all j))
    (fun _ _ u ↦ s.cowedge u (all _) (all _)), ?_, ?_⟩⟩
  · apply P.hom_ext
    · apply coendBifunctor.hom_ext
      intro j
      rw [P.inl_ι_assoc, ← Category.assoc, coend_ι_mapRight,
        Category.assoc, coendBifunctor.ι_desc, s.comp_g j (all j)]
      rfl
    · apply coendBifunctor.hom_ext
      intro j
      rw [P.inr_ι_assoc, ← Category.assoc, coend_ι_mapLeft,
        Category.assoc, coendBifunctor.ι_desc, s.comp_f j (all j)]
      rfl
  · apply coendBifunctor.hom_ext
    intro j
    rw [coendBifunctor.ι_desc_assoc, s.comp_p j (all j)]
    rfl

end PushoutProductLifting

section MainTheorem

variable {J : Type u} [Category.{v} J]
variable {A : Type wA} [Category.{zA} A] [ModelCategory A]
variable {B : Type wB} [Category.{zB} B] [ModelCategory B]
variable {C : Type wC} [Category.{zC} C] [ModelCategory C]
variable [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]
variable [HasColimitsOfSize.{v, max u v} B] [HasLimitsOfSize.{v, max u v} B]
variable [HasColimitsOfSize.{max u v, max u v} C]

/-- Pushout-product model axiom for `coendBifunctor tensor` on the Reedy model structures
on `J ⥤ A` and `Jᵒᵖ ⥤ B` (universe-polymorphic version). -/
theorem pushoutProductModelAxiom_coendBifunctor
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms)
    (tensor : A ⥤ B ⥤ C)
    (hPP : PushoutProductModelAxiom tensor)
    [∀ a : A, PreservesColimitsOfSize.{v, max u v} (tensor.obj a)]
    [∀ b : B, PreservesColimitsOfSize.{v, max u v} (tensor.flip.obj b)]
    [∀ a : A, PreservesColimitsOfShape WalkingSpan (tensor.obj a)]
    [∀ b : B, PreservesColimitsOfShape WalkingSpan (tensor.flip.obj b)] :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    letI : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
    letI : CategoryWithCofibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithCofibrations R.op B
    letI : CategoryWithFibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithFibrations R.op B
    letI : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ B) := reedyCategoryWithWeakEquivalences Jᵒᵖ B
    letI : ModelCategory (Jᵒᵖ ⥤ B) := reedyModelCategory R.op B hEndo.op
    PushoutProductModelAxiom (coendBifunctor (J := J) tensor) := by
  let : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  let : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
  let : CategoryWithCofibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithCofibrations R.op B
  let : CategoryWithFibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithFibrations R.op B
  let : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ B) := reedyCategoryWithWeakEquivalences Jᵒᵖ B
  let : ModelCategory (Jᵒᵖ ⥤ B) := reedyModelCategory R.op B hEndo.op
  intro F F' G G' f g P hf hg
  have hf_cof : ∀ j : J, Cofibration (relativeLatchingMap f R j) :=
    fun j ↦ (cofibration_iff _).2 ((cofibration_iff f).1 hf j)
  have hg_cof : ∀ j : J, Cofibration (relativeLatchingMap g R.op (Opposite.op j)) :=
    fun j ↦ (cofibration_iff _).2 ((cofibration_iff g).1 hg (Opposite.op j))
  refine ⟨(cofibration_iff _).2 ?_, fun htriv ↦ ?_⟩
  · rw [← trivialFibrations_llp]
    intro X Y p hp
    apply hasLiftingProperty_coendPushoutProduct R hEndo tensor f g P p
    intro j
    have hq := (hPP (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j))
      (Functor.PushoutObjObj.ofHasPushout tensor
        (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j)))
      (hf_cof j) (hg_cof j)).1
    have hqc := (cofibration_iff _).1 hq
    rw [← trivialFibrations_llp] at hqc
    exact hqc p hp
  · rw [← fibrations_llp]
    intro X Y p hp
    apply hasLiftingProperty_coendPushoutProduct R hEndo tensor f g P p
    intro j
    have hq_triv : trivialCofibrations C
        (Functor.PushoutObjObj.ofHasPushout tensor
          (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j))).ι := by
      refine (hPP (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j))
        (Functor.PushoutObjObj.ofHasPushout tensor
          (relativeLatchingMap f R j) (relativeLatchingMap g R.op (Opposite.op j)))
        (hf_cof j) (hg_cof j)).2 ?_
      rcases htriv with hfw | hgw
      · left
        have hft : reedyTrivialCofibrations R A f :=
          (reedyTrivialCofibrations_iff (R := R) (fun _ _ he ↦ hEndo.right_eq_id _ he) f).2
            ⟨(cofibration_iff f).1 hf, (weakEquivalence_iff f).1 hfw⟩
        exact ((mem_trivialCofibrations_iff _).1 (hft j)).2
      · right
        have hgt : reedyTrivialCofibrations R.op B g :=
          (reedyTrivialCofibrations_iff (R := R.op)
            (fun _ _ he ↦ hEndo.op.right_eq_id _ he) g).2
            ⟨(cofibration_iff g).1 hg, (weakEquivalence_iff g).1 hgw⟩
        exact ((mem_trivialCofibrations_iff _).1 (hgt (Opposite.op j))).2
    rw [← fibrations_llp] at hq_triv
    exact hq_triv p hp

/-- Corrected HTT Proposition A.2.9.26: if `tensor : A ⥤ B ⥤ C` is a left Quillen bifunctor
and `R : ReedyCategory J` is a `C`-small Reedy category with trivial distinguished
endomorphisms (`R.HasTrivialEndomorphisms`), then the coend bifunctor
`∫_J : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ C` is a left Quillen bifunctor with respect to the Reedy model
structures on `J ⥤ A` and `Jᵒᵖ ⥤ B`. -/
theorem isLeftQuillenBifunctor_coendBifunctor
    [UnivLE.{max u v, zC}]
    [HasColimitsOfSize.{zC, zC} A] [HasColimitsOfSize.{zC, zC} B]
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms)
    (tensor : A ⥤ B ⥤ C)
    (hQ : IsLeftQuillenBifunctor tensor) :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    letI : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
    letI : CategoryWithCofibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithCofibrations R.op B
    letI : CategoryWithFibrations (Jᵒᵖ ⥤ B) := reedyCategoryWithFibrations R.op B
    letI : CategoryWithWeakEquivalences (Jᵒᵖ ⥤ B) := reedyCategoryWithWeakEquivalences Jᵒᵖ B
    letI : ModelCategory (Jᵒᵖ ⥤ B) := reedyModelCategory R.op B hEndo.op
    IsLeftQuillenBifunctor (coendBifunctor (J := J) tensor) := by
  have : ∀ a : A, PreservesColimits (tensor.obj a) := hQ.1
  have : ∀ b : B, PreservesColimits (tensor.flip.obj b) := hQ.2.1
  have : UnivLE.{v, zC} := UnivLE.trans.{v, max u v, zC}
  have : ∀ a : A, PreservesColimitsOfSize.{v, max u v} (tensor.obj a) :=
    fun a ↦ preservesColimitsOfSize_of_univLE.{zC, zC, v, max u v} (tensor.obj a)
  have : ∀ b : B, PreservesColimitsOfSize.{v, max u v} (tensor.flip.obj b) :=
    fun b ↦ preservesColimitsOfSize_of_univLE.{zC, zC, v, max u v} (tensor.flip.obj b)
  have : ∀ a : A, PreservesColimitsOfSize.{0, 0} (tensor.obj a) :=
    fun a ↦ preservesSmallestColimits_of_preservesColimits (tensor.obj a)
  have : ∀ b : B, PreservesColimitsOfSize.{0, 0} (tensor.flip.obj b) :=
    fun b ↦ preservesSmallestColimits_of_preservesColimits (tensor.flip.obj b)
  refine ⟨fun F ↦ preservesColimitsOfSize_coendBifunctor_obj.{u, v, wA, zA, wB, zB, wC, zC, zC, zC} tensor F,
    fun G ↦ preservesColimitsOfSize_coendBifunctor_flip_obj.{u, v, wA, zA, wB, zB, wC, zC, zC, zC} tensor G,
    pushoutProductModelAxiom_coendBifunctor R hEndo tensor hQ.2.2⟩

end MainTheorem

end HigherToposTheory.ReedyCategory
