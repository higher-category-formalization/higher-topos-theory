module

public import HigherToposTheory.Chapter1.CompactCellSubtrees
public import HigherToposTheory.Chapter1.CellTreeOrderThinning
import HigherToposTheory.Chapter1.CellTreeSingleVertexExtension
import HigherToposTheory.Chapter1.LowerStageOrderRefinement
import HigherToposTheory.Chapter1.LowerStageDiagramAssembly

/-!
# Refinement to a κ-good cell tree

[HTT Lemma A.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=819),
April 2017, PDF pp. 819–820.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
  (T : CellTree S X A) (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- A κ-good refinement on the original vertices, with its comparison over the
root. The comparison uses the same generating arrows and is a pushout at each
actual latching map. -/
structure KappaGoodRefinement where
  Vertex : Type w
  order : PartialOrder Vertex
  wellFounded : @WellFoundedLT Vertex order.toLT
  vertexEquiv : Vertex ≃ A
  monotone : @Monotone Vertex A order.toPreorder _ vertexEquiv
  tree : @CellTree C _ _ S X Vertex order wellFounded
  good : tree.IsKappaGood κ
  comparison : tree.diagram ⟶ monotone.functor ⋙ T.diagram
  cellSource_eq (r : Vertex) : tree.cellSource r = T.cellSource (vertexEquiv r)
  cellTarget_eq (r : Vertex) : tree.cellTarget r = T.cellTarget (vertexEquiv r)
  cell_eq (r : Vertex) :
    tree.cell r ≫ eqToHom (cellTarget_eq r) = eqToHom (cellSource_eq r) ≫ T.cell (vertexEquiv r)
  attach_eq (r : Vertex) :
    letI := order
    tree.attach r ≫
        (thinningLatchingMap vertexEquiv monotone T.diagram tree.diagram comparison r).right =
      eqToHom (cellSource_eq r) ≫ T.attach (vertexEquiv r)
  cellMap_eq (r : Vertex) :
    tree.cellMap r ≫ (comparison.app r).right =
      eqToHom (cellTarget_eq r) ≫ T.cellMap (vertexEquiv r)
  latching_pushout (r : Vertex) :
    letI := order
    IsPushout (latchingMap tree.diagram r)
      (thinningLatchingMap vertexEquiv monotone T.diagram tree.diagram comparison r)
      (comparison.app r) (latchingMap T.diagram (vertexEquiv r))

namespace KappaGoodRefinement

variable {T κ} (D : T.KappaGoodRefinement κ)

instance : PartialOrder D.Vertex := D.order
instance : WellFoundedLT D.Vertex := D.wellFounded

/-- The canonical comparison on the actual colimits over an original lower set. -/
noncomputable def lowerIso {B : Set A} (hB : IsLowerSet B) :
    colimit (restrict D.tree.diagram (D.vertexEquiv ⁻¹' B)) ≅ colimit (restrict T.diagram B) :=
  thinningColimitIso _ _ _ _ _ D.latching_pushout hB

/-- The lower-set isomorphism is induced by the specified vertex maps. -/
@[reassoc (attr := simp)]
theorem ι_lowerIso_hom {B : Set A} (hB : IsLowerSet B) (b : D.vertexEquiv ⁻¹' B) :
    colimit.ι (restrict D.tree.diagram (D.vertexEquiv ⁻¹' B)) b ≫ (D.lowerIso hB).hom =
      D.comparison.app b.val ≫ colimit.ι (restrict T.diagram B) ⟨D.vertexEquiv b.val, b.property⟩ := by
  unfold lowerIso
  rw [thinningColimitIso_hom]
  exact colimit.ι_desc _ _

end KappaGoodRefinement

private structure VertexCell {R : Type w} [PartialOrder R]
    (e : R ↪ A) (he : Monotone e) (G : R ⥤ Under X) (η : G ⟶ he.functor ⋙ T.diagram)
    (r : R) where
  small : HasCardinalLT (Set.Iio r) κ
  attach : T.cellSource (e r) ⟶ (colimit (restrict G (Set.Iio r))).right
  cellMap : T.cellTarget (e r) ⟶ (G.obj r).right
  pushout : IsPushout (T.cell (e r)) attach cellMap (latchingMap G r).right
  attach_eq : attach ≫ (refinementLatchingMap e he T.diagram G η r).right = T.attach (e r)
  cellMap_eq : cellMap ≫ (η.app r).right = T.cellMap (e r)

namespace VertexCell

variable {T κ} {R : Type w} [PartialOrder R]
  {e : R ↪ A} {he : Monotone e} {G : R ⥤ Under X} {η : G ⟶ he.functor ⋙ T.diagram} {r : R}

omit [Fact κ.IsRegular] in
private theorem compare (d : VertexCell T κ e he G η r) :
    IsPushout (latchingMap G r) (refinementLatchingMap e he T.diagram G η r)
      (η.app r) (latchingMap T.diagram (e r)) := by
  apply IsPushout.of_map_of_faithful (Under.forget X)
  change IsPushout (latchingMap G r).right
    (refinementLatchingMap e he T.diagram G η r).right (η.app r).right
    (latchingMap T.diagram (e r)).right
  refine IsPushout.of_top ?_ ?_ d.pushout
  · rw [d.attach_eq, d.cellMap_eq]
    exact T.isPushout (e r)
  · change (latchingMap G r ≫ η.app r).right =
        (refinementLatchingMap e he T.diagram G η r ≫ latchingMap T.diagram (e r)).right
    apply congrArg Under.Hom.right
    apply colimit.hom_ext
    intro b
    rw [ι_latchingMap_assoc, ι_refinementLatchingMap_assoc, ι_latchingMap, η.naturality]
    rfl

private theorem original_leg_transport {a a' z z' : A}
    (hz : z = z') (ha : a = a') (h : a < z) (h' : a' < z') :
    (eqToHom (congrArg T.diagram.obj ha.symm) ≫
      colimit.ι (restrict T.diagram (Set.Iio z)) ⟨a, h⟩) ≫
        eqToHom (congrArg (fun x ↦ colimit (restrict T.diagram (Set.Iio x))) hz) =
      colimit.ι (restrict T.diagram (Set.Iio z')) ⟨a', h'⟩ := by
  subst z' a'
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transport the cell across an identification of a vertex and its full
predecessor diagram. -/
private noncomputable def transport (d : VertexCell T κ e he G η r)
    {Q : Type w} [PartialOrder Q] {e' : Q ↪ A} {he' : Monotone e'}
    {H : Q ⥤ Under X} {θ : H ⟶ he'.functor ⋙ T.diagram} {q : Q}
    (eq : e r = e' q) (p : Set.Iio r ≃o Set.Iio q)
    (α : restrict G (Set.Iio r) ≅ p.equivalence.functor ⋙ restrict H (Set.Iio q))
    (β : G.obj r ≅ H.obj q)
    (hmap : ∀ b : Set.Iio r,
      G.map (homOfLE b.property.le) ≫ β.hom =
        α.hom.app b ≫ H.map (homOfLE (p b).property.le))
    (hp : ∀ b : Set.Iio r, e b.val = e' (p b).val)
    (hη : ∀ b : Set.Iio r, η.app b.val =
      α.hom.app b ≫ θ.app (p b).val ≫ eqToHom (congrArg T.diagram.obj (hp b).symm))
    (hθ : η.app r = β.hom ≫ θ.app q ≫ eqToHom (congrArg T.diagram.obj eq.symm)) :
    VertexCell T κ e' he' H θ q := by
  let L := HasColimit.isoOfEquivalence p.equivalence α.symm
  have leg (b : Set.Iio r) :
      colimit.ι (restrict G (Set.Iio r)) b ≫ L.hom =
        α.hom.app b ≫ colimit.ι (restrict H (Set.Iio q)) (p b) :=
    HasColimit.ι_isoOfEquivalence_hom p.equivalence α.symm b
  have latch : latchingMap G r ≫ β.hom = L.hom ≫ latchingMap H q := by
    apply colimit.hom_ext
    intro b
    rw [ι_latchingMap_assoc, ← Category.assoc, leg, Category.assoc, ι_latchingMap]
    exact hmap b
  have compare : refinementLatchingMap e he T.diagram G η r ≫
        eqToHom (congrArg (fun a ↦ colimit (restrict T.diagram (Set.Iio a))) eq) =
      L.hom ≫ refinementLatchingMap e' he' T.diagram H θ q := by
    apply colimit.hom_ext
    intro b
    rw [ι_refinementLatchingMap_assoc, ← Category.assoc _ L.hom, leg, Category.assoc,
      ι_refinementLatchingMap, hη, Category.assoc, Category.assoc]
    congr 1
    exact congrArg (θ.app (p b).val ≫ ·)
      (by simpa only [Category.assoc] using original_leg_transport (T := T) eq (hp b) _ _)
  let U := eqToIso (congrArg T.cellSource eq)
  let V := eqToIso (congrArg T.cellTarget eq)
  have cellTransport {a a' : A} (h : a = a') :
      T.cell a ≫ eqToHom (congrArg T.cellTarget h) =
        eqToHom (congrArg T.cellSource h) ≫ T.cell a' := by
    subst a'
    simp
  have attachTransport {a a' : A} (h : a = a') :
      T.attach a ≫ (eqToHom (congrArg (fun x ↦ colimit (restrict T.diagram (Set.Iio x))) h)).right =
        eqToHom (congrArg T.cellSource h) ≫ T.attach a' := by
    subst a'
    simp
  have mapTransport {a a' : A} (h : a = a') :
      T.cellMap a ≫ (eqToHom (congrArg T.diagram.obj h)).right =
        eqToHom (congrArg T.cellTarget h) ≫ T.cellMap a' := by
    subst a'
    simp
  refine ⟨(hasCardinalLT_iff_of_equiv p.toEquiv κ).mp d.small,
    U.inv ≫ d.attach ≫ L.hom.right, V.inv ≫ d.cellMap ≫ β.hom.right, ?_, ?_, ?_⟩
  · refine d.pushout.of_iso U V ((Under.forget X).mapIso L) ((Under.forget X).mapIso β)
      (cellTransport eq) ?_ ?_ ?_
    · simp
    · simp
    · exact congrArg Under.Hom.right latch
  · have h := congrArg Under.Hom.right compare
    simp only [Under.comp_right] at h
    rw [Category.assoc, Category.assoc, ← h,
      ← Category.assoc d.attach, d.attach_eq, attachTransport eq]
    exact U.inv_hom_id_assoc _
  · have h : β.hom ≫ θ.app q = η.app r ≫ eqToHom (congrArg T.diagram.obj eq) := by
      rw [hθ]
      simp [Category.assoc]
    have hh := congrArg Under.Hom.right h
    simp only [Under.comp_right] at hh
    rw [Category.assoc, Category.assoc, hh,
      ← Category.assoc d.cellMap, d.cellMap_eq, mapTransport eq]
    exact V.inv_hom_id_assoc _

set_option backward.isDefEq.respectTransparency false in
private noncomputable def transportAlong (d : VertexCell T κ e he G η r)
    {Q : Type w} [PartialOrder Q] {e' : Q ↪ A} {he' : Monotone e'}
    {H : Q ⥤ Under X} {θ : H ⟶ he'.functor ⋙ T.diagram}
    (i : R ↪o Q) (hLower : IsLowerSet (Set.range i))
    (α : G ≅ i.monotone.functor ⋙ H)
    (eq : ∀ a, e a = e' (i a))
    (comm : ∀ a, η.app a = α.hom.app a ≫ θ.app (i a) ≫
      eqToHom (congrArg T.diagram.obj (eq a).symm)) :
    VertexCell T κ e' he' H θ (i r) := by
  let f : Set.Iio r → Set.Iio (i r) := fun a ↦ ⟨i a.val, i.strictMono a.property⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ Subtype.ext (i.injective (congrArg Subtype.val h)), ?_⟩
    intro a
    obtain ⟨b, hb⟩ := hLower a.property.le ⟨r, rfl⟩
    refine ⟨⟨b, i.lt_iff_lt.mp (hb ▸ a.property)⟩, Subtype.ext hb⟩
  let p : Set.Iio r ≃o Set.Iio (i r) :=
    { toEquiv := Equiv.ofBijective f bij
      map_rel_iff' := i.le_iff_le }
  let α' : restrict G (Set.Iio r) ≅ p.equivalence.functor ⋙ restrict H (Set.Iio (i r)) :=
    NatIso.ofComponents (fun a ↦ α.app a.val) (fun f ↦ α.hom.naturality (homOfLE (leOfHom f)))
  exact d.transport (eq r) p α' (α.app r)
    (fun b ↦ α.hom.naturality (homOfLE b.property.le)) (fun b ↦ eq b.val)
    (fun b ↦ comm b.val) (comm r)

end VertexCell

private def StageVertex (B : Set A) (_order : PartialOrder B) : Type w := B

private instance {B : Set A} (order : PartialOrder B) : PartialOrder (StageVertex B order) :=
  order

private def stageEmbedding {B : Set A} (order : PartialOrder B) : StageVertex B order ↪ A :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The diagram and local pushout witnesses on a stage, with its original
vertices bundled by the subset. -/
private structure Stage (B : Set A) where
  order : PartialOrder B
  monotone : Monotone (stageEmbedding order)
  diagram : StageVertex B order ⥤ Under X
  comparison : diagram ⟶ monotone.functor ⋙ T.diagram
  localCell (b : StageVertex B order) :
    VertexCell T κ (stageEmbedding order) monotone diagram comparison b

namespace Stage

variable {T κ} {B E J : Set A}

private abbrev Vertex (D : Stage T κ B) := StageVertex B D.order

private abbrev embedding (D : Stage T κ B) : D.Vertex ↪ A := stageEmbedding D.order

private instance (D : Stage T κ B) : WellFoundedLT D.Vertex :=
  Subrelation.wf (fun h ↦ lt_of_le_of_ne (D.monotone h.le)
    (fun eq ↦ h.ne (Subtype.ext eq))) (InvImage.wf D.embedding wellFounded_lt)

private def vertex (D : Stage T κ B) (b : A) (h : b ∈ B) : D.Vertex := ⟨b, h⟩

private abbrev sub (D : Stage T κ B) (E' : Stage T κ E) (h : B ⊆ E) (b : D.Vertex) :
    E'.Vertex :=
  E'.vertex (D.embedding b) (h b.property)

private abbrev G (D : Stage T κ B) : D.Vertex ⥤ Under X := D.diagram
private abbrev η (D : Stage T κ B) : D.G ⟶
    (show Monotone D.embedding from D.monotone).functor ⋙ T.diagram := D.comparison

private noncomputable def tree (D : Stage T κ B) : CellTree S X D.Vertex where
  diagram := D.G
  cellSource b := T.cellSource (D.embedding b)
  cellTarget b := T.cellTarget (D.embedding b)
  cell b := T.cell (D.embedding b)
  cell_mem b := T.cell_mem (D.embedding b)
  attach b := (D.localCell b).attach
  cellMap b := (D.localCell b).cellMap
  isPushout b := (D.localCell b).pushout

private structure Extends (D : Stage T κ B) (E' : Stage T κ E) (h : B ⊆ E) : Prop where
  le_iff (a b : D.Vertex) : D.sub E' h a ≤ D.sub E' h b ↔ a ≤ b
  obj (a : D.Vertex) : D.G.obj a = E'.G.obj (D.sub E' h a)
  naturality {a b : D.Vertex} (hab : a ≤ b) :
    D.G.map (homOfLE hab) ≫ eqToHom (obj b) =
      eqToHom (obj a) ≫ E'.G.map (homOfLE ((le_iff a b).mpr hab))
  comparison (a : D.Vertex) : eqToHom (obj a) ≫ E'.η.app (D.sub E' h a) = D.η.app a

namespace Extends

variable {D : Stage T κ B} {E' : Stage T κ E} {J' : Stage T κ J}
  {h : B ⊆ E} {h' : E ⊆ J}

set_option backward.isDefEq.respectTransparency false in
omit [Fact κ.IsRegular] in
private theorem refl (D : Stage T κ B) : D.Extends D Set.Subset.rfl where
  le_iff _ _ := Iff.rfl
  obj _ := rfl
  naturality _ := by simp [sub, vertex, embedding]
  comparison a := by
    change eqToHom (rfl : D.G.obj a = D.G.obj a) ≫ D.η.app a = _
    simp

end Extends

set_option backward.isDefEq.respectTransparency false in
omit [Fact κ.IsRegular] in
private theorem extendTrans {D : Stage T κ B} {E' : Stage T κ E} {J' : Stage T κ J}
    {h : B ⊆ E} {h' : E ⊆ J} (p : Extends D E' h) (q : Extends E' J' h') :
    Extends D J' (h.trans h') := by
  refine ⟨fun a b ↦ (q.le_iff (D.sub E' h a) (D.sub E' h b)).trans (p.le_iff a b),
    fun a ↦ (p.obj a).trans (q.obj (D.sub E' h a)), ?_, ?_⟩
  · intro a b hab
    let a' := D.sub E' h a
    let b' := D.sub E' h b
    let hab' := (p.le_iff a b).mpr hab
    change D.G.map (homOfLE hab) ≫ eqToHom ((p.obj b).trans (q.obj b')) =
      eqToHom ((p.obj a).trans (q.obj a')) ≫ J'.G.map (homOfLE ((q.le_iff a' b').mpr hab'))
    rw [← eqToHom_trans (p.obj b) (q.obj b'), ← eqToHom_trans (p.obj a) (q.obj a'),
      ← Category.assoc, p.naturality hab, Category.assoc, q.naturality hab', Category.assoc]
  · intro a
    let a' := D.sub E' h a
    change eqToHom ((p.obj a).trans (q.obj a')) ≫ J'.η.app (E'.sub J' h' a') = D.η.app a
    rw [← eqToHom_trans (p.obj a) (q.obj a'), Category.assoc, q.comparison a', p.comparison a]

private structure Attachment (D : Stage T κ B) (a : A) where
  support : LowerSet D.Vertex
  small : HasCardinalLT support.carrier κ
  below : ∀ b ∈ support.carrier, D.embedding b < a
  map : T.cellSource a ⟶ (colimit (restrict D.G support.carrier)).right
  factor : map ≫ (colimit.desc _ (refinementCocone D.embedding D.monotone T.diagram D.G D.η
    (V := Set.Iio a) below)).right = T.attach a

set_option backward.isDefEq.respectTransparency false in
private noncomputable def attachment (D : Stage T κ B) (a : A)
    (hB : Set.Iio a ⊆ B) (hc : IsCardinalPresentable (T.cellSource a) κ) :
    D.Attachment a := by
  classical
  let P := D.embedding ⁻¹' Set.Iio a
  have hP : IsLowerSet P := (IsLowerSet.Iio a).preimage D.monotone
  let F := restrict D.G P
  have small (b : P) : HasCardinalLT (Set.Iio b) κ :=
    (D.localCell b.val).small.of_injective
      (f := fun x ↦ (⟨x.val.val, x.property⟩ : Set.Iio b.val))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun (y : Set.Iio b.val) ↦ y.val) h)))
  let cmp := refinementColimitIso D.embedding D.monotone T.diagram D.G D.η
    (fun b ↦ (D.localCell b).compare) (IsLowerSet.Iio a)
    (fun b hb ↦ ⟨D.vertex b (hB hb), rfl⟩)
  let univ : (Set.univ : Set P) ≃o P :=
    { toEquiv := Equiv.Set.univ P
      map_rel_iff' := Iff.rfl }
  let iso := HasColimit.isoOfEquivalence univ.equivalence (Iso.refl (restrict F Set.univ))
  letI := hc
  let factored := exists_factor_through_smallLowerSet F κ small
    (T.attach a ≫ cmp.inv.right ≫ iso.inv.right)
  let K := factored.choose
  let j := factored.choose_spec.choose
  have hj := factored.choose_spec.choose_spec
  let K' : LowerSet D.Vertex :=
    ⟨Subtype.val '' K.val.carrier, by
      intro c b hbc hb
      obtain ⟨b', hb', he⟩ := hb
      have hcp : c ∈ P := he ▸ b'.property
      exact ⟨⟨b, hP hbc hcp⟩, K.val.lower' (show b ≤ b'.val from he.symm ▸ hbc) hb', rfl⟩⟩
  let reindex : K.val.carrier ≃o K'.carrier :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun x ↦ ⟨x.property.choose, x.property.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext
        ((show (x.val.val : D.Vertex) ∈ K'.carrier from
          ⟨x.val, x.property, rfl⟩)).choose_spec.2)
      right_inv := fun x ↦ Subtype.ext x.property.choose_spec.2
      map_rel_iff' := Iff.rfl }
  have below (b : D.Vertex) (hb : b ∈ K'.carrier) : D.embedding b < a := by
    obtain ⟨b', _, rfl⟩ := hb
    exact b'.property
  let transport := HasColimit.isoOfEquivalence (G := restrict D.G K'.carrier) reindex.equivalence
    (Iso.refl (restrict F K.val.carrier))
  let c := colimit.desc _ (refinementCocone D.embedding D.monotone T.diagram D.G D.η
    (V := Set.Iio a) below)
  have comm : transport.hom ≫ c =
      inclusion F (Set.subset_univ K.val.carrier) ≫ iso.hom ≫ cmp.hom := by
    apply colimit.hom_ext
    intro b
    dsimp only [transport, iso, c]
    simp only [HasColimit.ι_isoOfEquivalence_hom_assoc, Iso.refl_inv, NatTrans.id_app,
      Category.id_comp, ι_inclusion_assoc, colimit.ι_desc]
    change _ = colimit.ι (restrict D.G P) b.val ≫ cmp.hom
    dsimp only [cmp]
    rw [refinementColimitIso_hom, colimit.ι_desc]
    rfl
  refine ⟨K', (hasCardinalLT_iff_of_equiv reindex.toEquiv κ).mp K.property,
    below, j ≫ transport.hom.right, ?_⟩
  change (j ≫ transport.hom.right) ≫ c.right = _
  have hc' := congrArg Under.Hom.right comm
  simp only [Under.comp_right] at hc'
  rw [Category.assoc, hc', ← Category.assoc, hj]
  simp

private theorem map_eqToHom_pair {a b a' b' : A} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) (g : a' ⟶ b') :
    T.diagram.map f ≫ eqToHom (congrArg T.diagram.obj hb) =
      eqToHom (congrArg T.diagram.obj ha) ≫ T.diagram.map g := by
  subst a' b'
  rw [Subsingleton.elim f g]
  simp

set_option backward.isDefEq.respectTransparency false in
private noncomputable def reindex {R : Type w} [PartialOrder R] (g : R ≃ B)
    (he : Monotone (fun r ↦ (g r).val)) (G : R ⥤ Under X)
    (η : G ⟶ he.functor ⋙ T.diagram)
    (cells : ∀ r, VertexCell T κ (g.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
      he G η r) : Stage T κ B := by
  let o : PartialOrder B := PartialOrder.lift g.symm g.symm.injective
  let Q := StageVertex B o
  let e : Q ≃o R := { toEquiv := g.symm, map_rel_iff' := Iff.rfl }
  have h (b : Q) : (g (e b)).val = (stageEmbedding o) b :=
    congrArg Subtype.val (g.apply_symm_apply b)
  have hm : Monotone (stageEmbedding o) := by
    intro b c hbc
    rw [← h b, ← h c]
    exact he (e.monotone hbc)
  let H := e.monotone.functor ⋙ G
  let θ : H ⟶ hm.functor ⋙ T.diagram :=
    { app := fun b ↦ η.app (e b) ≫ eqToHom (congrArg T.diagram.obj (h b))
      naturality := by
        intro a b f
        change G.map (homOfLE (e.monotone (leOfHom f))) ≫ _ = _
        rw [← Category.assoc, η.naturality, Category.assoc]
        rw [Category.assoc]
        exact congrArg (η.app (e a) ≫ ·)
          (map_eqToHom_pair (T := T) (h a) (h b)
            (homOfLE (he (e.monotone (leOfHom f)))) (homOfLE (hm (leOfHom f)))) }
  refine ⟨o, hm, H, θ, fun b ↦ ?_⟩
  let i := e.symm.toOrderEmbedding
  let α : G ≅ i.monotone.functor ⋙ H := NatIso.ofComponents
    (fun a ↦ eqToIso (congrArg G.obj (e.apply_symm_apply a).symm))
    (fun {a b} f ↦ by
      change G.map f ≫ eqToHom (congrArg G.obj (e.apply_symm_apply b).symm) =
        eqToHom (congrArg G.obj (e.apply_symm_apply a).symm) ≫
          G.map (homOfLE (e.monotone (i.monotone (leOfHom f))))
      rw [← eqToHom_map G (e.apply_symm_apply b).symm,
        ← eqToHom_map G (e.apply_symm_apply a).symm, ← G.map_comp, ← G.map_comp]
      exact congrArg G.map (Subsingleton.elim _ _))
  have hrange : IsLowerSet (Set.range i) :=
    fun {_ b} _ _ ↦ ⟨e b, e.symm_apply_apply b⟩
  have eq (a : R) : (g a).val = stageEmbedding o (i a) := rfl
  have comm (a : R) : η.app a = α.hom.app a ≫ θ.app (i a) ≫
      eqToHom (congrArg T.diagram.obj (eq a).symm) := by
    change η.app a = eqToHom (congrArg G.obj (e.apply_symm_apply a).symm) ≫
      (η.app (e (i a)) ≫ eqToHom (congrArg T.diagram.obj (h (i a)))) ≫ _
    have comm' {b c : R} (p : b = c) :
        η.app c = eqToHom (congrArg G.obj p.symm) ≫ η.app b ≫
          eqToHom (congrArg (fun r ↦ T.diagram.obj (g r).val) p) := by
      subst c
      simp
    simp only [Category.assoc]
    rw [eqToHom_trans]
    exact comm' (e.apply_symm_apply a)
  have d := (cells (e b)).transportAlong i hrange α eq comm
  exact e.symm_apply_apply b ▸ d

/-- The order on the insertion has exactly the old comparisons and the chosen
incoming edges into the newly attached vertex. -/
private noncomputable def insertionEquiv (D : Stage T κ B) (a : A) (ha : a ∉ B)
    (K : LowerSet D.Vertex) : ExtensionVertex K ≃ (insert a B : Set A) := by
  classical
  refine
    { toFun := fun r ↦ match r with
        | .old b => ⟨D.embedding b, Set.mem_insert_of_mem _ b.property⟩
        | .new => ⟨a, Set.mem_insert _ _⟩
      invFun := fun b ↦ if h : b.val = a then .new else
        .old (D.vertex b.val ((Set.mem_insert_iff.mp b.property).resolve_left h))
      left_inv := ?_
      right_inv := ?_ }
  · rintro (b | _)
    · have hn : D.embedding b ≠ a := fun h ↦ ha (h ▸ b.property)
      change (if h : D.embedding b = a then ExtensionVertex.new else
        ExtensionVertex.old (D.vertex _ _)) = (ExtensionVertex.old b : ExtensionVertex K)
      exact dite_eq_right hn
    · simp
  · intro b
    by_cases h : b.val = a
    · simpa [h] using (Subtype.ext h.symm :
        (⟨a, Set.mem_insert a B⟩ : (insert a B : Set A)) = b)
    · apply Subtype.ext
      simp only [dite_eq_right h]
      rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def successor (D : Stage T κ B) (a : A)
    (ha : a ∉ B) (hB : Set.Iio a ⊆ B)
    (hc : IsCardinalPresentable (T.cellSource a) κ) :
    { E' : Stage T κ (insert a B) // D.Extends E' (fun _ ↦ Set.mem_insert_of_mem _) } := by
  classical
  let d := D.attachment a hB hc
  let K := d.support
  let g := D.insertionEquiv a ha K
  let e := g.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he : Monotone e := by
    intro b c h
    cases b <;> cases c
    · exact D.monotone h
    · exact (d.below _ h).le
    · exact h.elim
    · exact le_rfl
  let V := D.tree.extendVertex K (T.cell a) (T.cell_mem a) d.map
  let c := colimit.desc _ (refinementCocone D.embedding D.monotone T.diagram D.G D.η
    (V := Set.Iio a) d.below)
  let E := extensionSupportIso K D.G (f := T.cell a) d.map
  let compare := D.tree.extensionComparison K T a d.map c d.factor
  have push := D.tree.isPushout_extensionComparison K T a d.map c d.factor
  have leg (b : K.carrier) :
      colimit.ι (restrict V.diagram (Set.Iio (.new : ExtensionVertex K)))
        (ExtensionVertex.newPredecessors K b) ≫ E.inv =
      colimit.ι (restrict D.G K.carrier) b := by
    have hb : colimit.ι (restrict D.G K.carrier) b ≫ E.hom =
        colimit.ι (restrict V.diagram (Set.Iio (.new : ExtensionVertex K)))
          (ExtensionVertex.newPredecessors K b) :=
      ι_extensionSupportIso_hom K D.G (f := T.cell a) d.map b
    rw [← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have square : latchingMap V.diagram .new ≫ compare =
      (E.inv ≫ c) ≫ latchingMap T.diagram a := push.w
  let app (b : ExtensionVertex K) : V.diagram.obj b ⟶ T.diagram.obj (e b) :=
    match b with
    | .old b => D.η.app b
    | .new => compare
  let θ : V.diagram ⟶ he.functor ⋙ T.diagram :=
    { app := app
      naturality := by
        intro b b' f
        have h := leOfHom f
        cases b <;> cases b'
        · exact D.η.naturality (homOfLE h)
        · rename_i b
          let k : K.carrier := ⟨b, h⟩
          let p := ExtensionVertex.newPredecessors K k
          change V.diagram.map (homOfLE (show ExtensionVertex.old b ≤ .new from h)) ≫ compare =
            D.η.app b ≫ T.diagram.map (homOfLE (d.below b h).le)
          rw [← ι_latchingMap_assoc V.diagram _ p, square, ← Category.assoc,
            ← Category.assoc, leg k]
          dsimp only [c]
          rw [colimit.ι_desc, Category.assoc, ι_latchingMap]
        · exact h.elim
        · have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst f
          simp }
  have L : refinementLatchingMap e he T.diagram V.diagram θ .new = E.inv ≫ c := by
    apply colimit.hom_ext
    intro b
    obtain ⟨k, rfl⟩ := (ExtensionVertex.newPredecessors K).surjective b
    rw [ι_refinementLatchingMap, ← Category.assoc, leg k]
    change _ = colimit.ι _ k ≫ c
    exact (colimit.ι_desc (refinementCocone D.embedding D.monotone T.diagram D.G D.η
      (V := Set.Iio a) d.below) k).symm
  let old : D.Vertex ↪o ExtensionVertex K :=
    { toFun := .old, inj' := fun _ _ h ↦ ExtensionVertex.old.inj h
      map_rel_iff' := Iff.rfl }
  have oldLower : IsLowerSet (Set.range old) := by
    rintro _ (b | _) hb ⟨b', rfl⟩
    · exact ⟨b, rfl⟩
    · exact hb.elim
  let oldDiagram : D.G ≅ old.monotone.functor ⋙ V.diagram :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have localCell (r : ExtensionVertex K) : VertexCell T κ e he V.diagram θ r := by
    cases r with
    | old b =>
      exact (D.localCell b).transportAlong old oldLower oldDiagram (fun _ ↦ rfl)
        (fun b ↦ by
          change D.η.app b = 𝟙 _ ≫ D.η.app b ≫ eqToHom rfl
          simp)
    | new =>
      refine ⟨(hasCardinalLT_iff_of_equiv
        (ExtensionVertex.newPredecessors K).toEquiv κ).mp d.small, V.attach .new,
        V.cellMap .new, V.isPushout .new, ?_, ?_⟩
      · rw [L]
        change (d.map ≫ E.hom.right) ≫ E.inv.right ≫ c.right = _
        rw [Category.assoc, Under.hom_right_inv_right_assoc]
        exact d.factor
      · exact D.tree.cellMap_extensionComparison_right K T a d.map c d.factor
  let D' := reindex g he V.diagram θ localCell
  let ins : B ⊆ insert a B := fun _ ↦ Set.mem_insert_of_mem _
  have hg (b : D.Vertex) : g.symm (D.sub D' ins b) = .old b :=
    g.symm_apply_apply (.old b)
  refine ⟨D', ?_⟩
  refine
    { le_iff := fun b b' ↦ ?_
      obj := fun b ↦ congrArg V.diagram.obj (hg b).symm
      naturality := ?_
      comparison := ?_ }
  · change g.symm _ ≤ g.symm _ ↔ _
    exact (hg b).symm ▸ (hg b').symm ▸ Iff.rfl
  · intro b b' hb
    have hbb : g.symm (D.sub D' ins b) ≤ g.symm (D.sub D' ins b') := by
      rw [hg, hg]
      exact hb
    change V.diagram.map (homOfLE (show old b ≤ old b' from hb)) ≫
        eqToHom (congrArg V.diagram.obj (hg b').symm) =
      eqToHom (congrArg V.diagram.obj (hg b).symm) ≫ V.diagram.map (homOfLE hbb)
    rw [← eqToHom_map V.diagram (hg b').symm, ← eqToHom_map V.diagram (hg b).symm,
      ← V.diagram.map_comp, ← V.diagram.map_comp]
    exact congrArg V.diagram.map (Subsingleton.elim _ _)
  · intro b
    change eqToHom (congrArg V.diagram.obj (hg b).symm) ≫
      (θ.app (g.symm (D.sub D' (fun _ ↦ Set.mem_insert_of_mem _) b)) ≫ _) = θ.app (.old b)
    have aux {r r' : ExtensionVertex K} (h : r = r') :
        eqToHom (congrArg V.diagram.obj h.symm) ≫
          θ.app r ≫ eqToHom (congrArg (fun b ↦ T.diagram.obj (e b)) h) = θ.app r' := by
      subst r'
      simp
    exact aux (hg b)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def glued {I : Type w} [LinearOrder I] [WellFoundedLT I]
    {stage : I → Set A} (D : ∀ j, Stage T κ (stage j)) (mono : Monotone stage)
    (lower : ∀ j, IsLowerSet (stage j))
    (inc : ∀ j, stage j ⊆ E) (cover : ∀ a ∈ E, ∃ j, a ∈ stage j)
    (coh : ∀ {j k : I} (h : j ≤ k), (D j).Extends (D k) (mono h)) :
    { D' : Stage T κ E // ∀ j : I, (D j).Extends D' (inc j) } := by
  let onE (j : I) : Set E := Subtype.val ⁻¹' stage j
  let f (j : I) (b : onE j) : (D j).Vertex := (D j).vertex b.val.val b.property
  let R : LowerStageOrderRefinement onE :=
    { monotone := fun _ _ h _ ha ↦ mono h ha
      isLower := fun j _ _ hab hb ↦ lower j hab hb
      cover := fun b ↦ cover b.val b.property
      order := fun j ↦ PartialOrder.lift (f j)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (D j).embedding h)))
      refines := fun {j} _ _ h ↦ (D j).monotone h
      compatible := fun {j k} h a b ↦ ((coh (j := j) (k := k) h).le_iff (f j a) (f j b)).symm }
  let sIso (j : I) : R.refinedStage j ≃o (D j).Vertex :=
    { toFun := fun b ↦ (D j).vertex b.val.val b.property
      invFun := fun b ↦ ⟨⟨(D j).embedding b, inc j b.property⟩, b.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦
        (R.comparable_iff_stage (j := j) ⟨a.val, a.property⟩ ⟨b.val, b.property⟩).symm }
  let J : LowerStageDiagram R.refinedStage (Under X) :=
    { monotone := R.monotone_refinedStage
      isLower := R.isLower_refinedStage
      cover := R.cover_refinedStage
      diagram := fun j ↦ (sIso j).monotone.functor ⋙ (D j).G
      transition := fun {j k} h ↦ NatIso.ofComponents (fun b ↦ eqToIso ((coh h).obj (sIso j b)))
        (fun f ↦ (coh h).naturality ((sIso j).monotone (leOfHom f)))
      transition_comp := fun {i j k} h h' b ↦ by
        let a := sIso i b
        let a' := (D i).sub (D j) (mono h) a
        change eqToHom ((coh h).obj a) ≫ eqToHom ((coh h').obj a') =
          eqToHom ((coh (h.trans h')).obj a)
        exact eqToHom_trans _ _ }
  let e : R.Vertex ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have he : Monotone e := fun _ _ h ↦ R.monotone_vertexEquiv h
  let G : R.Vertex ⥤ Under X := J.assemble
  let θ : G ⟶ he.functor ⋙ T.diagram :=
    { app := fun b ↦ (D (J.first b)).η.app (sIso (J.first b) (J.firstVertex b))
      naturality := by
        intro a b f
        let h := J.first_mono (leOfHom f)
        let j := J.first a
        let k := J.first b
        let a₀ := sIso j (J.firstVertex a)
        let a₁ := (D j).sub (D k) (mono h) a₀
        let b₁ := sIso k (J.firstVertex b)
        have ha := J.isLower k (leOfHom f) (J.mem_first b)
        have hab : a₁ ≤ b₁ := (sIso k).monotone
          (show (⟨a, ha⟩ : R.refinedStage k) ≤ J.firstVertex b from leOfHom f)
        change (eqToHom ((coh h).obj a₀) ≫ (D k).G.map (homOfLE hab)) ≫ (D k).η.app b₁ =
          (D j).η.app a₀ ≫ T.diagram.map (homOfLE (he (leOfHom f)))
        rw [Category.assoc, (D k).η.naturality (homOfLE hab), ← Category.assoc, (coh h).comparison]
        rfl }
  let into (j : I) : (D j).Vertex ↪o R.Vertex :=
    { toFun := fun a ↦ (sIso j).symm a |>.val
      inj' := fun _ _ h ↦ (sIso j).symm.injective (Subtype.ext h)
      map_rel_iff' := (sIso j).symm.le_iff_le }
  have intoLower (j : I) : IsLowerSet (Set.range (into j)) := by
    rintro _ b hbc ⟨a, rfl⟩
    let b' : R.refinedStage j :=
      ⟨b, R.isLower_refinedStage j hbc ((sIso j).symm a).property⟩
    exact ⟨sIso j b', congrArg Subtype.val ((sIso j).symm_apply_apply b')⟩
  let α (j : I) : (D j).G ≅ (into j).monotone.functor ⋙ G :=
    NatIso.ofComponents
      (fun a ↦ (J.restrictIso j).symm.app ((sIso j).symm a))
      (fun f ↦ (J.restrictIso j).inv.naturality (homOfLE ((sIso j).symm.monotone (leOfHom f))))
  have reverse (j : I) (a : (D j).Vertex) : (D j).G.obj a = G.obj (into j a) := by
    let b : R.refinedStage j := (sIso j).symm a
    exact (((coh (J.first_le b.property)).obj (sIso _ (J.firstVertex b.val))).trans
      (congrArg (D j).G.obj ((sIso j).apply_symm_apply a))).symm
  have eqα (j : I) (a : (D j).Vertex) : (α j).hom.app a = eqToHom (reverse j a) := by
    change ((J.restrictIso j).app ((sIso j).symm a)).inv = _
    apply (cancel_epi ((J.restrictIso j).app ((sIso j).symm a)).hom).mp
    rw [Iso.hom_inv_id]
    change _ = (J.restrictIso j).hom.app ((sIso j).symm a) ≫ eqToHom (reverse j a)
    rw [LowerStageDiagram.restrictIso_hom_app]
    let b := (sIso j).symm a
    change _ = eqToHom ((coh (J.first_le b.property)).obj
      (sIso _ (J.firstVertex b.val))) ≫ eqToHom (reverse j a)
    rw [eqToHom_trans, eqToHom_refl]
    rfl
  have comm (j : I) (a : (D j).Vertex) :
      (α j).hom.app a ≫ θ.app (into j a) = (D j).η.app a := by
    let b : R.refinedStage j := (sIso j).symm a
    let k := J.first b.val
    have h := J.first_le b.property
    have hh := (coh h).comparison (sIso k (J.firstVertex b.val))
    apply (cancel_epi ((J.restrictIso j).app b).hom).mp
    change ((J.restrictIso j).app b).hom ≫ ((J.restrictIso j).app b).inv ≫
      θ.app b.val = _
    rw [Iso.hom_inv_id_assoc]
    exact hh.symm
  let cells (b : R.Vertex) : VertexCell T κ e he G θ b := by
    let j := J.first b
    let a := sIso j (J.firstVertex b)
    have hb : into j a = b :=
      congrArg Subtype.val ((sIso j).symm_apply_apply (J.firstVertex b))
    have d := ((D j).localCell a).transportAlong (e' := e) (θ := θ) (into j) (intoLower j) (α j) (fun _ ↦ rfl)
      (fun a ↦ by simpa only [eqToHom_refl, Category.comp_id] using (comm j a).symm)
    exact hb ▸ d
  let D' : Stage T κ E := ⟨LowerStageOrderRefinement.instPartialOrderVertex R, he, G, θ, cells⟩
  refine ⟨D', fun j ↦ ⟨fun a b ↦ (into j).le_iff_le, reverse j, ?_, ?_⟩⟩
  · intro a b hab
    have hn := (α j).hom.naturality (homOfLE hab)
    rw [eqα, eqα] at hn
    exact hn
  · intro a
    exact (eqα j a) ▸ comm j a

section Exhaustion

private instance : WellFoundedLT (WellOrderExtension A) :=
  WellFounded.wellOrderExtension.wellFounded_lt (fun a b : A ↦ a < b)

private abbrev Index (A : Type w) := WellOrderExtension A

private def strictlyBefore (i : Index A) : Set A :=
  { a | toWellOrderExtension a < i }

private def through (i : Index A) : Set A :=
  { a | toWellOrderExtension a ≤ i }

private theorem through_mono : Monotone (through (A := A)) :=
  fun _ _ h _ ha ↦ ha.trans h

private theorem through_lower (i : Index A) : IsLowerSet (through i) :=
  fun _ _ hab hb ↦ (toWellOrderExtension_strictMono.monotone hab).trans hb

private theorem prefix_lower (i : Index A) : IsLowerSet (strictlyBefore i) :=
  fun _ _ hab hb ↦ (toWellOrderExtension_strictMono.monotone hab).trans_lt hb

private theorem through_insert (i : Index A) :
    through i = insert (toWellOrderExtension.symm i) (strictlyBefore i) := by
  ext a
  change toWellOrderExtension a ≤ i ↔
    a ∈ insert (toWellOrderExtension.symm i) (strictlyBefore i)
  rw [Set.mem_insert_iff]
  exact le_iff_eq_or_lt.trans
    (or_congr_left (show toWellOrderExtension a = i ↔ a = toWellOrderExtension.symm i from
      (Equiv.eq_symm_apply toWellOrderExtension).symm))

omit [Fact κ.IsRegular] in
private theorem cast_extends {D : Stage T κ B} {E' : Stage T κ E}
    {h : B ⊆ E} (eq : E = J) (H : D.Extends E' h) (h' : B ⊆ J) :
    D.Extends (eq ▸ E') h' := by
  subst J
  exact H

set_option backward.isDefEq.respectTransparency false in
private noncomputable def next (i : Index A)
    (hc : IsCardinalPresentable (T.cellSource (toWellOrderExtension.symm i)) κ)
    (D : ∀ j : Set.Iio i, Stage T κ (through j.val))
    (coh : ∀ {j k : Set.Iio i} (h : j ≤ k), (D j).Extends (D k) (through_mono h)) :
    { E' : Stage T κ (through i) // ∀ j : Set.Iio i, (D j).Extends E' (through_mono j.property.le) } := by
  let before := glued D (fun _ _ h ↦ through_mono h) (fun j ↦ through_lower j.val)
    (E := strictlyBefore i) (fun j a hb ↦
      show toWellOrderExtension a < i from
        (show toWellOrderExtension a ≤ j.val from hb).trans_lt j.property)
    (fun a ha ↦ ⟨⟨toWellOrderExtension a, ha⟩, by exact le_refl (toWellOrderExtension a)⟩) coh
  have hi : toWellOrderExtension (toWellOrderExtension.symm i : A) = i :=
    toWellOrderExtension.apply_symm_apply i
  have hn : toWellOrderExtension.symm i ∉ strictlyBefore (A := A) i := by
    change ¬ toWellOrderExtension (toWellOrderExtension.symm i : A) < i
    rw [hi]
    exact lt_irrefl i
  have hb : Set.Iio (toWellOrderExtension.symm i : A) ⊆ strictlyBefore i := by
    intro a ha
    exact (toWellOrderExtension_strictMono ha).trans_le hi.le
  let after := before.val.successor _ hn hb hc
  refine ⟨(through_insert i).symm ▸ after.val, fun j ↦ ?_⟩
  exact cast_extends (through_insert i).symm (extendTrans (before.property j) after.property) _

variable (hc : ∀ a, IsCardinalPresentable (T.cellSource a) κ)

/-- Earlier recursive values have compatible stage diagrams and comparisons.
This condition holds at every step, including at the empty prefix. -/
private def ValidHistory (i : Index A)
    (f : ∀ j : Set.Iio i, Option (Stage T κ (through j.val))) : Prop :=
  ∃ D : ∀ j : Set.Iio i, Stage T κ (through j.val), (∀ j, f j = some (D j)) ∧
    ∀ {j k : Set.Iio i} (h : j ≤ k), (D j).Extends (D k) (through_mono h)

private noncomputable def runStep (i : Index A)
    (f : ∀ j : Index A, j < i → Option (Stage T κ (through j))) :
    Option (Stage T κ (through i)) := by
  classical
  exact if h : ValidHistory i (fun j : Set.Iio i ↦ f j.val j.property) then
    some ((next i (hc (toWellOrderExtension.symm i)) h.choose h.choose_spec.2).val)
  else none

private noncomputable def run (i : Index A) : Option (Stage T κ (through i)) :=
  wellFounded_lt.fix (runStep hc) i

private theorem run_eq (i : Index A) :
    run hc i = runStep hc i (fun j _ ↦ run hc j) :=
  WellFounded.fix_eq _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem run_exists (i : Index A) :
    ∃ D : Stage T κ (through i), run hc i = some D ∧
      ∀ j (hj : j < i), ∃ E' : Stage T κ (through j), run hc j = some E' ∧
        E'.Extends D (through_mono hj.le) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let earlier (j : Set.Iio i) := (ih j.val j.property).choose
    have he (j : Set.Iio i) : run hc j.val = some (earlier j) :=
      (ih j.val j.property).choose_spec.1
    have coh {j k : Set.Iio i} (h : j ≤ k) :
        (earlier j).Extends (earlier k) (through_mono h) := by
      rcases lt_or_eq_of_le h with hlt | rfl
      · obtain ⟨D, hD, hExt⟩ := (ih k.val k.property).choose_spec.2 j.val hlt
        have eq := Option.some.inj ((he j).symm.trans hD)
        subst D
        exact hExt
      · exact Extends.refl _
    have hValid : ValidHistory i (fun j : Set.Iio i ↦ run hc j.val) :=
      ⟨earlier, he, coh⟩
    let D := next i (hc (toWellOrderExtension.symm i)) hValid.choose hValid.choose_spec.2
    refine ⟨D.val, ?_, fun j hj ↦ ⟨hValid.choose ⟨j, hj⟩, hValid.choose_spec.1 ⟨j, hj⟩, D.property ⟨j, hj⟩⟩⟩
    rw [run_eq]
    unfold runStep
    rw [dite_eq_left hValid]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def finish : Stage T κ (Set.univ : Set A) := by
  let D (i : Index A) := (run_exists hc i).choose
  have eqs (i : Index A) : run hc i = some (D i) := (run_exists hc i).choose_spec.1
  have coh {j k : Index A} (h : j ≤ k) : (D j).Extends (D k) (through_mono h) := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · obtain ⟨E', hE, hExt⟩ := (run_exists hc k).choose_spec.2 j hlt
      have eq := Option.some.inj ((eqs j).symm.trans hE)
      subst E'
      exact hExt
    · exact Extends.refl _
  exact (glued D through_mono through_lower (fun _ ↦ Set.subset_univ _)
    (fun a _ ↦ ⟨toWellOrderExtension a, by exact le_refl (toWellOrderExtension a)⟩) coh).val

end Exhaustion

end Stage

/-- HTT Lemma A.1.5.7. The hypotheses on presentability are needed only for
the actual generators of the tree. Colimits of the vertex-index universe
suffice, and all comparisons are maps under the original root. -/
noncomputable def kappaGoodRefinement
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ)
    (hTarget : ∀ a, IsCardinalPresentable (T.cellTarget a) κ) :
    T.KappaGoodRefinement κ := by
  let D := Stage.finish hSource
  let e : D.Vertex ≃ A := Equiv.Set.univ A
  exact
    { Vertex := D.Vertex
      order := inferInstance
      wellFounded := inferInstance
      vertexEquiv := e
      monotone := D.monotone
      tree := D.tree
      good := ⟨fun r ↦ hSource (e r), fun r ↦ hTarget (e r), fun r ↦ (D.localCell r).small⟩
      comparison := D.η
      cellSource_eq := fun _ ↦ rfl
      cellTarget_eq := fun _ ↦ rfl
      cell_eq := fun r ↦ (Category.comp_id (T.cell (e r))).trans
        (Category.id_comp (T.cell (e r))).symm
      attach_eq := fun r ↦ (D.localCell r).attach_eq.trans (Category.id_comp _).symm
      cellMap_eq := fun r ↦ (D.localCell r).cellMap_eq.trans
        (Category.id_comp _).symm
      latching_pushout := fun r ↦ (D.localCell r).compare }

end HigherToposTheory.CellTree
