module

public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
public import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import HigherToposTheory.Chapter3.MarkedTriangleRestrictions
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter4.FatJoin

/-!
# Cartesian transport along a cone

Generic steps toward the comparison step of HTT Lemma 6.3.3.6
(`CartesianSectionMappingComparison`): composing with the `p`-Cartesian transformation
`α : g ⟶ δ x` identifies mapping spaces of sections with mapping spaces of `X`.

Fix a marked fibration `Y` over `S` with the right lifting property against marked anodyne maps,
and a map `τ : Δ² × L ⟶ S`. Over `S`, the triangle `(Δ²)♯ₗ₂ × L♯` (final edge `1 → 2` marked)
restricts to its edges `{0,1}`, `{0,2}` and `{1,2}`. Fixing the value `u` at the vertex `0` and
the value `α` on the edge `{1,2}`, the fibers of these restrictions are
* `fibW`: maps of the whole triangle,
* `fibΓ`: maps of the edge `{0,1}` (from `u` to the source of `α`), and
* `fibF`: maps of the edge `{0,2}` (from `u` to the target of `α`).

The restrictions `fibW ⟶ fibΓ` and `fibW ⟶ fibF` are trivial Kan fibrations
(`trivialKanFibrations_toΓ`, `trivialKanFibrations_toF`), since the horns `Λ²₁` and `Λ²₂` of
the marked triangle are marked anodyne. They are natural in `L`, so for `ι : L' ⟶ L` the
restriction of `fibF` along `ι` is a homotopy equivalence as soon as the restriction of `fibΓ`
is (`hasSimplicialHomotopyInverse_resF`). This is the "composition with `α`" step of the printed
proof, in the form of HTT Proposition 2.4.4.2 for marked mapping spaces.

The module also proves that `Map♭_S(-, Y)` carries pushouts to pullbacks
(`isPullback_flatMapOverPrecomp`) and that postcomposition with a categorical fibration on fat
undercategory fibers over a point is a left fibration (`isLeftFibration_fatFiberPost`, a base
change of HTT Proposition 4.2.1.6).

Identifying `fibΓ` with mapping spaces of Cartesian sections and `fibF` with the strict
undercategory fibers of the comparison `θ` is not done here.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CartesianConeTransport

open MarkedSSet

variable {S : SSet.{u}}

/-- A marked simplicial set `A` over `S` through a map `A ⟶ S` of underlying simplicial sets. -/
abbrev shape (A : MarkedSSet.{u}) (b : A.obj ⟶ S) : MarkedSSetOver S :=
  Over.mk ((sharpHomEquiv A S).symm b)

/-- A marked map compatible with the maps to `S`, as a map of shapes over `S`. -/
abbrev shapeHom {A A' : MarkedSSet.{u}} (f : A ⟶ A') {b : A.obj ⟶ S} {b' : A'.obj ⟶ S}
    (h : f.hom ≫ b' = b) : shape A b ⟶ shape A' b' :=
  Over.homMk f (MarkedSSet.hom_ext h)

/-- The constant marked map at a vertex. -/
abbrev constHom (A : MarkedSSet.{u}) {D : MarkedSSet.{u}} (v : D.obj _⦋0⦌) : A ⟶ D :=
  ⟨SSet.const v, fun _ ↦ by rw [SSet.comp_const]; exact D.const_mem v⟩

/-- The inclusion `L♯ ⟶ D × L♯` at a vertex `v` of `D`. -/
abbrev vertexHom (D : MarkedSSet.{u}) (v : D.obj _⦋0⦌) (L : SSet.{u}) :
    sharp.obj L ⟶ D ⊗ sharp.obj L :=
  lift (constHom _ v) (𝟙 _)

/-- The cylinder `Δ¹ × L ⟶ L ⋆ Δ⁰` collapsing `{1} × L` to the cone point. -/
abbrev coneCylinder (L : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ L ⟶ simplicialJoin L Δ[0] :=
  lift (lift (snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
    fatJoinCylinderComparison L Δ[0]

theorem vertex_zero_coneCylinder (L : SSet.{u}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫ coneCylinder L =
      simplicialJoinInl L Δ[0] := by
  have h : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫
      lift (lift (snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) =
      lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    · simp [SSet.ι₀]
  rw [coneCylinder, ← Category.assoc, h, Category.assoc, ι₀_fatJoinCylinderComparison]
  simp

theorem vertex_one_coneCylinder (L : SSet.{u}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 L) ≫ coneCylinder L =
      SSet.stdSimplex.isTerminalObj₀.from L ≫ simplicialJoinInr L Δ[0] := by
  have h : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 L) ≫
      lift (lift (snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) =
      lift (𝟙 L) (SSet.stdSimplex.isTerminalObj₀.from L) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    · simp [SSet.ι₁]
  rw [coneCylinder, ← Category.assoc, h, Category.assoc, ι₁_fatJoinCylinderComparison]
  simp

/-! ### A pushout criterion for marked simplicial sets -/

/-- A square of marked simplicial sets is a pushout when its underlying square is a pushout and
every marked edge of the corner is the image of a marked edge of one of the two sides, or
degenerate. -/
theorem isPushout_of_marked {A B C P : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f.hom g.hom inl.hom inr.hom)
    (hm : ∀ e ∈ P.marked, (∃ e' ∈ B.marked, e' ≫ inl.hom = e) ∨
      (∃ e' ∈ C.marked, e' ≫ inr.hom = e) ∨ ∃ x, SSet.const x = e) :
    IsPushout f g inl inr := by
  refine IsPushout.of_isColimit' ⟨MarkedSSet.hom_ext h.w⟩
    (PushoutCocone.isColimitAux' _ fun s ↦ ?_)
  have hs : f.hom ≫ s.inl.hom = g.hom ≫ s.inr.hom := congrArg Hom.hom s.condition
  let l : P ⟶ s.pt :=
    { hom := h.desc s.inl.hom s.inr.hom hs
      map_mem := fun {e} he ↦ by
        rcases hm e he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ | ⟨x, rfl⟩
        · rw [Category.assoc, h.inl_desc]
          exact s.inl.map_mem he'
        · rw [Category.assoc, h.inr_desc]
          exact s.inr.map_mem he'
        · rw [SSet.const_comp]
          exact s.pt.const_mem _ }
  refine ⟨l, MarkedSSet.hom_ext (h.inl_desc _ _ _), MarkedSSet.hom_ext (h.inr_desc _ _ _), ?_⟩
  intro m hm₁ hm₂
  apply MarkedSSet.hom_ext
  exact h.hom_ext ((congrArg Hom.hom hm₁).trans (h.inl_desc _ _ _).symm)
    ((congrArg Hom.hom hm₂).trans (h.inr_desc _ _ _).symm)

/-- A pushout of shapes over `S`, checked on the underlying marked simplicial sets. -/
theorem isPushout_shape {A B C P : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (w : f ≫ inl = g ≫ inr)
    (h : IsPushout f.left g.left inl.left inr.left) : IsPushout f g inl inr :=
  IsPushout.of_map (Over.forget _) w h
/-! ### The two horns of `Δ²` as marked pushouts -/

/-- `Δ²` with its final edge `1 → 2` marked. -/
local notation "Δ²₁₂" => stdSimplexFinalEdgeMarked 1

theorem δ_zero_eq_finalEdge : (SSet.stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) =
    finalEdge 1 :=
  congrArg SSet.stdSimplex.map (by ext i; fin_cases i <;> rfl)

theorem δ_zero_mem_marked : (SSet.stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ∈
    (Δ²₁₂).marked := by
  rw [δ_zero_eq_finalEdge]
  exact Or.inl rfl

/-- A marked edge of `Δ²₁₂` lying in a horn is the edge `1 → 2` or degenerate. -/
theorem horn_marked_cases {i : Fin 3} {e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, i] : SSet.{u})}
    (he : e ∈ ((Δ²₁₂).comap Λ[2, i].ι).marked) (h0 : (0 : Fin 3) ≠ i) :
    e = SSet.horn.ι i 0 h0 ∨ ∃ x, SSet.const x = e := by
  rcases he with he | ⟨x, hx⟩
  · left
    rw [Set.mem_singleton_iff, ← δ_zero_eq_finalEdge, ← SSet.horn.ι_ι i 0 h0] at he
    exact (cancel_mono _).1 he
  · right
    refine ⟨e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0), (cancel_mono Λ[2, i].ι).1 ?_⟩
    rw [SSet.const_comp, ← hx]
    have hv := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦
      f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hx
    exact congrArg SSet.const (by simpa using hv.symm)


/-- The edge `1 → 2` of a horn of `Δ²` containing it, as a marked edge. -/
abbrev hornFinalEdge (i : Fin 3) (h0 : (0 : Fin 3) ≠ i) :
    sharp.obj Δ[1] ⟶ (Δ²₁₂).comap Λ[2, i].ι :=
  sharpEdge (SSet.horn.ι i 0 h0) (by
    show SSet.horn.ι i 0 h0 ≫ Λ[2, i].ι ∈ (Δ²₁₂).marked
    rw [SSet.horn.ι_ι]
    exact δ_zero_mem_marked)

/-- An edge of a horn of `Δ²`, as a map out of `(Δ¹)♭`. -/
abbrev hornEdge (i j : Fin 3) (hj : j ≠ i) : flat.obj Δ[1] ⟶ (Δ²₁₂).comap Λ[2, i].ι :=
  (flatHomEquiv _ _).symm (SSet.horn.ι i j hj)

/-- `Λ²₂ = Δ^{02} ⊔_{2} Δ^{12}`, with `1 → 2` marked. -/
theorem isPushout_horn₂₂ :
    IsPushout (flat.map (SSet.stdSimplex.δ 0) : flat.obj Δ[0] ⟶ flat.obj Δ[1])
      ((flatHomEquiv _ (sharp.obj Δ[1])).symm (SSet.stdSimplex.δ 0))
      (hornEdge 2 1 (by decide)) (hornFinalEdge 2 (by decide)) :=
  isPushout_of_marked SSet.horn₂₂.isPushout (fun e he ↦ by
    rcases horn_marked_cases he (by decide) with rfl | h
    · exact Or.inr (Or.inl ⟨𝟙 _, trivial, Category.id_comp _⟩)
    · exact Or.inr (Or.inr h))

/-- `Λ²₁ = Δ^{01} ⊔_{1} Δ^{12}`, with `1 → 2` marked. -/
theorem isPushout_horn₂₁ :
    IsPushout (flat.map (SSet.stdSimplex.δ 0) : flat.obj Δ[0] ⟶ flat.obj Δ[1])
      ((flatHomEquiv _ (sharp.obj Δ[1])).symm (SSet.stdSimplex.δ 1))
      (hornEdge 1 2 (by decide)) (hornFinalEdge 1 (by decide)) :=
  isPushout_of_marked SSet.horn₂₁.isPushout (fun e he ↦ by
    rcases horn_marked_cases he (by decide) with rfl | h
    · exact Or.inr (Or.inl ⟨𝟙 _, trivial, Category.id_comp _⟩)
    · exact Or.inr (Or.inr h))

/-- `(Λ²₁, {1 → 2}) ⊆ (Δ², {1 → 2})` is marked anodyne: it is a pushout of `(Λ²₁)♭ ⊆ (Δ²)♭`. -/
theorem markedAnodyne_innerHorn :
    markedAnodyne (comapHom (Δ²₁₂) Λ[2, 1].ι) := by
  have : IsIso ((flatHomEquiv _ ((Δ²₁₂).comap Λ[2, 1].ι)).symm (𝟙 _)).hom :=
    inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ((flatHomEquiv _ (Δ²₁₂)).symm (𝟙 Δ[2])).hom := inferInstanceAs (IsIso (𝟙 _))
  have h : IsPushout (flat.map Λ[2, 1].ι)
      ((flatHomEquiv _ ((Δ²₁₂).comap Λ[2, 1].ι)).symm (𝟙 _))
      ((flatHomEquiv _ (Δ²₁₂)).symm (𝟙 _)) (comapHom (Δ²₁₂) Λ[2, 1].ι) :=
    isPushout_of_marked (IsPushout.of_vert_isIso ⟨rfl⟩) (fun e he ↦ by
      rcases he with he | hx
      · rw [Set.mem_singleton_iff] at he
        subst he
        refine Or.inr (Or.inl ⟨SSet.horn.ι 1 0 (by decide), ?_, ?_⟩)
        · show SSet.horn.ι 1 0 _ ≫ Λ[2, 1].ι ∈ (Δ²₁₂).marked
          rw [SSet.horn.ι_ι]
          exact δ_zero_mem_marked
        · exact (SSet.horn.ι_ι _ _ _).trans δ_zero_eq_finalEdge
      · exact Or.inr (Or.inr hx))
  exact markedAnodyne.of_isPushout h.flip
    (markedAnodyne_flat_map_horn_ι (n := 2) (i := 1) (by decide) (by decide))

/-! ### A pasting lemma for fibers -/

/-- Let `Q = A ×_V B` and let `ρ : P ⟶ Q` be a trivial Kan fibration. The strict fiber of
`P ⟶ Y × B` (through `ρ`, `Q ⟶ A ⟶ Y` and `Q ⟶ B`) over `(y, β)` maps to the strict fiber of
`A ⟶ Y × V` over `(y, β|_V)` by a trivial Kan fibration. -/
theorem trivialKanFibrations_fiberMap {P Q A B V Y : SSet.{u}} (ρ : P ⟶ Q)
    (hρ : trivialKanFibrations ρ) {qa : Q ⟶ A} {qb : Q ⟶ B} {ha : A ⟶ V} {hb : B ⟶ V}
    (hpb : IsPullback qa qb ha hb) (r : A ⟶ Y) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (β : (Δ[0] : SSet.{u}) ⟶ B) (c₀ : P ⟶ Y) (hc₀ : c₀ = ρ ≫ qa ≫ r) (c₁ : P ⟶ B)
    (hc₁ : c₁ = ρ ≫ qb) (d : pullback (lift c₀ c₁) (lift y β) ⟶
      pullback (lift r ha) (lift y (β ≫ hb)))
    (hd₁ : d ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ρ ≫ qa)
    (hd₂ : d ≫ pullback.snd _ _ = pullback.snd _ _) :
    trivialKanFibrations d := by
  have hF : pullback.fst (lift r ha) (lift y (β ≫ hb)) ≫ ha =
      pullback.snd (lift r ha) (lift y (β ≫ hb)) ≫ β ≫ hb := by
    have := pullback.condition (f := lift r ha) (g := lift y (β ≫ hb)) =≫ snd _ _
    simpa using this
  have hF' : pullback.fst (lift r ha) (lift y (β ≫ hb)) ≫ r =
      pullback.snd (lift r ha) (lift y (β ≫ hb)) ≫ y := by
    have := pullback.condition (f := lift r ha) (g := lift y (β ≫ hb)) =≫ fst _ _
    simpa using this
  let j : pullback (lift r ha) (lift y (β ≫ hb)) ⟶ Q := hpb.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ β) (by rw [hF, Category.assoc])
  have hj₁ : j ≫ qa = pullback.fst _ _ := hpb.lift_fst _ _ _
  have hj₂ : j ≫ qb = pullback.snd _ _ ≫ β := hpb.lift_snd _ _ _
  have hbot : IsPullback j (pullback.snd (lift r ha) (lift y (β ≫ hb))) (lift (qa ≫ r) qb)
      (lift y β) := by
    refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.isLimitAux' _ fun t ↦ ?_)
    · apply CartesianMonoidalCategory.hom_ext
      · simp [reassoc_of% hj₁, hF']
      · simp [hj₂]
    · have e₁ : t.fst ≫ qa ≫ r = t.snd ≫ y := by
        simpa using t.condition =≫ fst _ _
      have e₂ : t.fst ≫ qb = t.snd ≫ β := by
        simpa using t.condition =≫ snd _ _
      refine ⟨pullback.lift (t.fst ≫ qa) t.snd ?_, ?_, ?_, ?_⟩
      · apply CartesianMonoidalCategory.hom_ext
        · simpa using e₁
        · simp only [Category.assoc, lift_snd]
          rw [hpb.w, reassoc_of% e₂]
      · apply hpb.hom_ext
        · simp [hj₁]
        · simp [hj₂, e₂]
      · simp
      · intro m hm₁ hm₂
        change m ≫ j = t.fst at hm₁
        refine pullback.hom_ext (f := lift r ha) (g := lift y (β ≫ hb)) ?_ ?_
        · rw [pullback.lift_fst, ← hm₁]
          exact (congrArg (m ≫ ·) hj₁).symm.trans (Category.assoc _ _ _).symm
        · rw [pullback.lift_snd]
          exact hm₂
  have hout : IsPullback (pullback.fst (lift c₀ c₁) (lift y β))
      (d ≫ pullback.snd (lift r ha) (lift y (β ≫ hb))) (ρ ≫ lift (qa ≫ r) qb) (lift y β) := by
    rw [hd₂]
    have e : ρ ≫ lift (qa ≫ r) qb = lift c₀ c₁ := by
      rw [hc₀, hc₁]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e]
    exact IsPullback.of_hasPullback _ _
  have htop : IsPullback (pullback.fst (lift c₀ c₁) (lift y β)) d ρ j := by
    refine IsPullback.of_bot hout ?_ hbot
    apply hpb.hom_ext
    · rw [Category.assoc, Category.assoc, hj₁, hd₁]
    · have := pullback.condition (f := lift c₀ c₁) (g := lift y β) =≫ snd _ _
      simp only [Category.assoc, lift_snd] at this
      rw [Category.assoc, Category.assoc, hj₂, ← Category.assoc d, hd₂, ← this, hc₁]
  exact trivialKanFibrations.of_isPullback htop hρ


/-! ### Mapping spaces out of a pushout -/

section MapOver

variable (Y : MarkedSSetOver S)

theorem flatMapOver_hom_ext {K : SSet.{u}} {A : MarkedSSetOver S}
    {a b : K ⟶ (flatMapOver A Y : SSet.{u})}
    (h : (flatMapOverEquiv K A Y a).1 = (flatMapOverEquiv K A Y b).1) : a = b :=
  (flatMapOverEquiv K A Y).injective (Subtype.ext h)

theorem flatMapOverPrecomp_comp {A B C : MarkedSSetOver S} (f : A ⟶ B) (g : B ⟶ C) :
    flatMapOverPrecomp (f ≫ g) Y = flatMapOverPrecomp g Y ≫ flatMapOverPrecomp f Y := by
  apply flatMapOver_hom_ext
  have h1 := flatMapOverEquiv_comp_precomp (f ≫ g) Y (𝟙 _)
  have h2 := flatMapOverEquiv_comp_precomp f Y (flatMapOverPrecomp g Y)
  have h3 := flatMapOverEquiv_comp_precomp g Y (𝟙 _)
  rw [Category.id_comp] at h1 h3
  rw [h1, h2, h3, Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- `Map♭_S(-, Y)` carries a pushout of marked simplicial sets over `S` to a pullback. -/
theorem isPullback_flatMapOverPrecomp {A B C P : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr) :
    IsPullback (flatMapOverPrecomp inl Y) (flatMapOverPrecomp inr Y)
      (flatMapOverPrecomp f Y) (flatMapOverPrecomp g Y) := by
  have w : flatMapOverPrecomp inl Y ≫ flatMapOverPrecomp f Y =
      flatMapOverPrecomp inr Y ≫ flatMapOverPrecomp g Y := by
    rw [← flatMapOverPrecomp_comp, ← flatMapOverPrecomp_comp, h.w]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let α := flatMapOverEquiv s.pt B Y s.fst
  let β := flatMapOverEquiv s.pt C Y s.snd
  have hαβ : flat.obj s.pt ◁ f.left ≫ α.1 = flat.obj s.pt ◁ g.left ≫ β.1 := by
    rw [← flatMapOverEquiv_comp_precomp, ← flatMapOverEquiv_comp_precomp, s.condition]
  have hpo : IsPushout (flat.obj s.pt ◁ f.left) (flat.obj s.pt ◁ g.left)
      (flat.obj s.pt ◁ inl.left) (flat.obj s.pt ◁ inr.left) :=
    (h.map (Over.forget _)).map (tensorLeft (flat.obj s.pt))
  have hφ : hpo.desc α.1 β.1 hαβ ≫ Y.hom = snd _ _ ≫ P.hom := by
    apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc, α.2, whiskerLeft_snd_assoc, Over.w inl]
    · rw [hpo.inr_desc_assoc, β.2, whiskerLeft_snd_assoc, Over.w inr]
  refine ⟨(flatMapOverEquiv s.pt P Y).symm ⟨_, hφ⟩, ?_, ?_, ?_⟩
  · apply flatMapOver_hom_ext
    change (flatMapOverEquiv s.pt B Y (_ ≫ flatMapOverPrecomp inl Y)).1 = _
    rw [flatMapOverEquiv_comp_precomp, Equiv.apply_symm_apply]
    exact hpo.inl_desc _ _ _
  · apply flatMapOver_hom_ext
    change (flatMapOverEquiv s.pt C Y (_ ≫ flatMapOverPrecomp inr Y)).1 = _
    rw [flatMapOverEquiv_comp_precomp, Equiv.apply_symm_apply]
    exact hpo.inr_desc _ _ _
  · intro m hm₁ hm₂
    apply flatMapOver_hom_ext
    rw [Equiv.apply_symm_apply]
    apply hpo.hom_ext
    · rw [hpo.inl_desc, ← flatMapOverEquiv_comp_precomp]
      exact congrArg (fun t ↦ (flatMapOverEquiv s.pt B Y t).1) hm₁
    · rw [hpo.inr_desc, ← flatMapOverEquiv_comp_precomp]
      exact congrArg (fun t ↦ (flatMapOverEquiv s.pt C Y t).1) hm₂

end MapOver


/-! ### The triangle `(Δ², {1 → 2}) × L♯` -/

section Triangle

variable {L : SSet.{u}} (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ S)

/-- The shape `D × L♯` over `S`, through `d : D ⟶ Δ²` and `τ : Δ² × L ⟶ S`. -/
abbrev sh (D : MarkedSSet.{u}) (d : D.obj ⟶ Δ[2]) : MarkedSSetOver S :=
  shape (D ⊗ sharp.obj L) ((d ▷ L) ≫ τ)

/-- A marked map over `Δ²`, times `L♯`, as a map of shapes over `S`. -/
abbrev shM {D D' : MarkedSSet.{u}} (m : D ⟶ D') {d : D.obj ⟶ Δ[2]} {d' : D'.obj ⟶ Δ[2]}
    (hm : m.hom ≫ d' = d) : sh τ D d ⟶ sh τ D' d' :=
  shapeHom (m ▷ sharp.obj L) (by
    show (m ▷ sharp.obj L).hom ≫ (d' ▷ L) ≫ τ = (d ▷ L) ≫ τ
    rw [whiskerRight_hom]
    show (m.hom ▷ L) ≫ (d' ▷ L) ≫ τ = (d ▷ L) ≫ τ
    rw [← Category.assoc, ← comp_whiskerRight, hm])

theorem shM_comp {D D' D'' : MarkedSSet.{u}} (m : D ⟶ D') (m' : D' ⟶ D'')
    {d : D.obj ⟶ Δ[2]} {d' : D'.obj ⟶ Δ[2]} {d'' : D''.obj ⟶ Δ[2]}
    (hm : m.hom ≫ d' = d) (hm' : m'.hom ≫ d'' = d') :
    shM τ m hm ≫ shM τ m' hm' =
      shM τ (m ≫ m') (by rw [comp_hom, Category.assoc, hm', hm]) := by
  apply Over.OverMorphism.ext
  exact (comp_whiskerRight m m' (sharp.obj L)).symm

theorem shM_congr {D D' : MarkedSSet.{u}} {m m' : D ⟶ D'} {d : D.obj ⟶ Δ[2]}
    {d' : D'.obj ⟶ Δ[2]} (h : m = m') (hm : m.hom ≫ d' = d) (hm' : m'.hom ≫ d' = d) :
    shM τ m hm = shM τ m' hm' := by
  subst h
  rfl

/-- A pushout of marked simplicial sets over `Δ²`, times `L♯`, is a pushout of shapes. -/
theorem isPushout_shM {A B C P : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ P}
    {inr : C ⟶ P} (h : IsPushout f g inl inr) {a : A.obj ⟶ Δ[2]} {b : B.obj ⟶ Δ[2]}
    {c : C.obj ⟶ Δ[2]} {d : P.obj ⟶ Δ[2]} (hf : f.hom ≫ b = a) (hg : g.hom ≫ c = a)
    (hl : inl.hom ≫ d = b) (hr : inr.hom ≫ d = c) :
    IsPushout (shM τ f hf) (shM τ g hg) (shM τ inl hl) (shM τ inr hr) :=
  isPushout_shape (by rw [shM_comp, shM_comp]; exact shM_congr τ h.w _ _)
    (h.map (tensorRight (sharp.obj L)))

/-- A vertex of `Δ²`. -/
abbrev standardTriangleVertex (i : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)

/-- `Δ²` with its edge `1 → 2` marked. -/
abbrev Tri : MarkedSSetOver S := sh τ (Δ²₁₂) (𝟙 _)

/-- The edge `0 → 2`. -/
abbrev E02 : MarkedSSetOver S := sh τ (flat.obj Δ[1]) (SSet.stdSimplex.δ 1)

/-- The edge `0 → 1`. -/
abbrev E01 : MarkedSSetOver S := sh τ (flat.obj Δ[1]) (SSet.stdSimplex.δ 2)

/-- The marked edge `1 → 2`. -/
abbrev E12 : MarkedSSetOver S := sh τ (sharp.obj Δ[1]) (SSet.stdSimplex.δ 0)

/-- A vertex. -/
abbrev Vx (i : Fin 3) : MarkedSSetOver S := sh τ (flat.obj Δ[0]) (standardTriangleVertex i)

/-- The horn `Λ²₁`. -/
abbrev H1 : MarkedSSetOver S := sh τ ((Δ²₁₂).comap Λ[2, 1].ι) Λ[2, 1].ι

/-- The horn `Λ²₂`. -/
abbrev H2 : MarkedSSetOver S := sh τ ((Δ²₁₂).comap Λ[2, 2].ι) Λ[2, 2].ι

theorem δ_comp_δ_vtx {i : Fin 2} {j : Fin 3} {k : Fin 3}
    (h : (SimplexCategory.δ i ≫ SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ k) :
    (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.stdSimplex.δ j =
      standardTriangleVertex k := by
  change _ = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k)
  rw [← h]
  exact (SSet.stdSimplex.map_comp _ _).symm

/-- The long edge `0 → 2` of `(Δ², {1 → 2})`. -/
abbrev longEdge : flat.obj (Δ[1] : SSet.{u}) ⟶ Δ²₁₂ :=
  (flatHomEquiv _ _).symm (SSet.stdSimplex.δ 1)

omit τ in
/-- `(Δ^{02})♭ ⊆ (Δ², {1 → 2})` is marked anodyne: it attaches the marked edge `1 → 2` at the
vertex `2` and then fills the marked horn `Λ²₂`. -/
theorem markedAnodyne_longEdge : markedAnodyne longEdge.{u} := by
  have h : hornEdge 2 1 (by decide) ≫ lastHornInclusion 1 = longEdge.{u} :=
    MarkedSSet.hom_ext (by exact SSet.horn.ι_ι _ _ _)
  rw [← h]
  exact markedAnodyne.comp_mem _ _
    (markedAnodyne.of_isPushout isPushout_horn₂₂ markedAnodyne_terminalVertexToSharpEdge)
    (markedAnodyne_lastHornInclusion 1)

abbrev t02 : E02 τ ⟶ Tri τ := shM τ longEdge (by rw [Category.comp_id]; rfl)
abbrev t01 : E01 τ ⟶ Tri τ :=
  shM τ ((flatHomEquiv _ _).symm (SSet.stdSimplex.δ 2)) (by rw [Category.comp_id]; rfl)
abbrev t12 : E12 τ ⟶ Tri τ := shM τ (sharpEdge _ δ_zero_mem_marked) (by rw [Category.comp_id]; rfl)
abbrev h1 : H1 τ ⟶ Tri τ := shM τ (comapHom _ _) (by rw [Category.comp_id]; rfl)
abbrev h2 : H2 τ ⟶ Tri τ := shM τ (comapHom _ _) (by rw [Category.comp_id]; rfl)
abbrev a02 : E02 τ ⟶ H2 τ := shM τ (hornEdge 2 1 (by decide)) (by exact SSet.horn.ι_ι _ _ _)
abbrev a12 : E12 τ ⟶ H2 τ :=
  shM τ (hornFinalEdge 2 (by decide)) (by exact SSet.horn.ι_ι _ _ _)
abbrev b01 : E01 τ ⟶ H1 τ := shM τ (hornEdge 1 2 (by decide)) (by exact SSet.horn.ι_ι _ _ _)
abbrev b12 : E12 τ ⟶ H1 τ :=
  shM τ (hornFinalEdge 1 (by decide)) (by exact SSet.horn.ι_ι _ _ _)
abbrev e02₀ : Vx τ 0 ⟶ E02 τ :=
  shM τ (flat.map (SSet.stdSimplex.δ 1)) (δ_comp_δ_vtx (by decide))
abbrev e02₂ : Vx τ 2 ⟶ E02 τ :=
  shM τ (flat.map (SSet.stdSimplex.δ 0)) (δ_comp_δ_vtx (by decide))
abbrev e01₀ : Vx τ 0 ⟶ E01 τ :=
  shM τ (flat.map (SSet.stdSimplex.δ 1)) (δ_comp_δ_vtx (by decide))
abbrev e01₁ : Vx τ 1 ⟶ E01 τ :=
  shM τ (flat.map (SSet.stdSimplex.δ 0)) (δ_comp_δ_vtx (by decide))
abbrev e12₁ : Vx τ 1 ⟶ E12 τ :=
  shM τ ((flatHomEquiv _ (sharp.obj Δ[1])).symm (SSet.stdSimplex.δ 1)) (δ_comp_δ_vtx (by decide))
abbrev e12₂ : Vx τ 2 ⟶ E12 τ :=
  shM τ ((flatHomEquiv _ (sharp.obj Δ[1])).symm (SSet.stdSimplex.δ 0)) (δ_comp_δ_vtx (by decide))

theorem isPushout_H2 : IsPushout (e02₂ τ) (e12₂ τ) (a02 τ) (a12 τ) :=
  isPushout_shM τ isPushout_horn₂₂ _ _ _ _

theorem isPushout_H1 : IsPushout (e01₁ τ) (e12₁ τ) (b01 τ) (b12 τ) :=
  isPushout_shM τ isPushout_horn₂₁ _ _ _ _

theorem a02_h2 : a02 τ ≫ h2 τ = t02 τ := by
  rw [shM_comp]
  exact shM_congr τ (MarkedSSet.hom_ext (by exact SSet.horn.ι_ι _ _ _)) _ _

theorem a12_h2 : a12 τ ≫ h2 τ = t12 τ := by
  rw [shM_comp]
  exact shM_congr τ (MarkedSSet.hom_ext (by exact SSet.horn.ι_ι _ _ _)) _ _

theorem b01_h1 : b01 τ ≫ h1 τ = t01 τ := by
  rw [shM_comp]
  exact shM_congr τ (MarkedSSet.hom_ext (by exact SSet.horn.ι_ι _ _ _)) _ _

theorem b12_h1 : b12 τ ≫ h1 τ = t12 τ := by
  rw [shM_comp]
  exact shM_congr τ (MarkedSSet.hom_ext (by exact SSet.horn.ι_ι _ _ _)) _ _

theorem vertex_eq {D D' : MarkedSSet.{u}} {d : D.obj ⟶ Δ[2]} {d' : D'.obj ⟶ Δ[2]}
    {i : Fin 3} (m : flat.obj Δ[0] ⟶ D) (m' : flat.obj Δ[0] ⟶ D') (n : D ⟶ Δ²₁₂)
    (n' : D' ⟶ Δ²₁₂) (hm : m.hom ≫ d = standardTriangleVertex i)
    (hm' : m'.hom ≫ d' = standardTriangleVertex i)
    (hn : n.hom ≫ 𝟙 _ = d) (hn' : n'.hom ≫ 𝟙 _ = d') :
    shM τ m hm ≫ shM τ n hn = shM τ m' hm' ≫ shM τ n' hn' := by
  rw [shM_comp, shM_comp]
  refine shM_congr τ (MarkedSSet.hom_ext ?_) _ _
  rw [comp_hom, comp_hom]
  rw [Category.comp_id] at hn hn'
  rw [hn, hn', hm, hm']

end Triangle


/-! ### The three fibers and the two trivial fibrations -/

section Fibers

variable (Y : MarkedSSetOver S) {L : SSet.{u}} (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ S)

/-- Restriction `Map♭_S(B, Y) ⟶ Map♭_S(A, Y)` along a map of shapes. -/
abbrev Mp {A B : MarkedSSetOver S} (f : A ⟶ B) :
    (flatMapOver B Y : SSet.{u}) ⟶ (flatMapOver A Y : SSet.{u}) :=
  flatMapOverPrecomp f Y

theorem Mp_comp {A B C : MarkedSSetOver S} (f : A ⟶ B) (g : B ⟶ C) :
    Mp Y (f ≫ g) = Mp Y g ≫ Mp Y f :=
  flatMapOverPrecomp_comp Y f g

theorem e01₀_t01 : e01₀ τ ≫ t01 τ = e02₀ τ ≫ t02 τ := vertex_eq τ _ _ _ _ _ _ _ _

theorem e01₁_t01 : e01₁ τ ≫ t01 τ = e12₁ τ ≫ t12 τ := vertex_eq τ _ _ _ _ _ _ _ _

theorem e02₂_t02 : e02₂ τ ≫ t02 τ = e12₂ τ ≫ t12 τ := vertex_eq τ _ _ _ _ _ _ _ _

variable (u : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u}))
  (α : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))

/-- Maps out of the triangle with vertex `0` at `u` and edge `1 → 2` at `α`. -/
abbrev fibW : SSet.{u} :=
  pullback (lift (Mp Y (t02 τ) ≫ Mp Y (e02₀ τ)) (Mp Y (t12 τ))) (lift u α)

/-- Maps out of the edge `0 → 2` from `u` to the target of `α`. -/
abbrev fibF : SSet.{u} :=
  pullback (lift (Mp Y (e02₀ τ)) (Mp Y (e02₂ τ))) (lift u (α ≫ Mp Y (e12₂ τ)))

/-- Maps out of the edge `0 → 1` from `u` to the source of `α`. -/
abbrev fibΓ : SSet.{u} :=
  pullback (lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ))) (lift u (α ≫ Mp Y (e12₁ τ)))

@[reassoc]
theorem fibW_condition₀ :
    pullback.fst (lift (Mp Y (t02 τ) ≫ Mp Y (e02₀ τ)) (Mp Y (t12 τ))) (lift u α) ≫
        Mp Y (t02 τ) ≫ Mp Y (e02₀ τ) = pullback.snd _ _ ≫ u := by
  simpa using pullback.condition
    (f := lift (Mp Y (t02 τ) ≫ Mp Y (e02₀ τ)) (Mp Y (t12 τ))) (g := lift u α) =≫ fst _ _

@[reassoc]
theorem fibW_condition₁ :
    pullback.fst (lift (Mp Y (t02 τ) ≫ Mp Y (e02₀ τ)) (Mp Y (t12 τ))) (lift u α) ≫
        Mp Y (t12 τ) = pullback.snd _ _ ≫ α := by
  simpa using pullback.condition
    (f := lift (Mp Y (t02 τ) ≫ Mp Y (e02₀ τ)) (Mp Y (t12 τ))) (g := lift u α) =≫ snd _ _

/-- Restriction to the edge `0 → 2`. -/
def toF : fibW Y τ u α ⟶ fibF Y τ u α :=
  pullback.lift (pullback.fst _ _ ≫ Mp Y (t02 τ)) (pullback.snd _ _) (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa using fibW_condition₀ Y τ u α
    · have h := congrArg (Mp Y) (e02₂_t02 τ)
      rw [Mp_comp, Mp_comp] at h
      simp only [Category.assoc, lift_snd]
      rw [h, ← Category.assoc, fibW_condition₁, Category.assoc])

/-- Restriction to the edge `0 → 1`. -/
def toΓ : fibW Y τ u α ⟶ fibΓ Y τ u α :=
  pullback.lift (pullback.fst _ _ ≫ Mp Y (t01 τ)) (pullback.snd _ _) (by
    apply CartesianMonoidalCategory.hom_ext
    · have h := congrArg (Mp Y) (e01₀_t01 τ)
      rw [Mp_comp, Mp_comp] at h
      simp only [Category.assoc, lift_fst]
      rw [h]
      simpa using fibW_condition₀ Y τ u α
    · have h := congrArg (Mp Y) (e01₁_t01 τ)
      rw [Mp_comp, Mp_comp] at h
      simp only [Category.assoc, lift_snd]
      rw [h, ← Category.assoc, fibW_condition₁, Category.assoc])

variable {Y} (hY : markedAnodyne.rlp Y.hom)

include hY in
/-- Restriction from the triangle to the edge `0 → 2` is a trivial Kan fibration on fibers. -/
theorem trivialKanFibrations_toF : trivialKanFibrations (toF Y τ u α) := by
  have ha := congrArg (Mp Y) (a02_h2 τ)
  have hb := congrArg (Mp Y) (a12_h2 τ)
  rw [Mp_comp] at ha hb
  refine trivialKanFibrations_fiberMap (Mp Y (h2 τ))
    (trivialKanFibrations_flatMapOverPrecomp (h2 τ)
      (markedAnodyne_whiskerRight (markedAnodyne_lastHornInclusion 1) _) hY)
    (isPullback_flatMapOverPrecomp Y (isPushout_H2 τ)) (Mp Y (e02₀ τ)) u α _
    (by rw [← ha, Category.assoc]) _ hb.symm (toF Y τ u α) ?_ (pullback.lift_snd _ _ _)
  rw [toF, pullback.lift_fst, ha]

include hY in
/-- Restriction from the triangle to the edge `0 → 1` is a trivial Kan fibration on fibers. -/
theorem trivialKanFibrations_toΓ : trivialKanFibrations (toΓ Y τ u α) := by
  have ha := congrArg (Mp Y) (b01_h1 τ)
  have hb := congrArg (Mp Y) (b12_h1 τ)
  have h0 := congrArg (Mp Y) (e01₀_t01 τ)
  rw [Mp_comp] at ha hb
  rw [Mp_comp, Mp_comp] at h0
  refine trivialKanFibrations_fiberMap (Mp Y (h1 τ))
    (trivialKanFibrations_flatMapOverPrecomp (h1 τ)
      (markedAnodyne_whiskerRight markedAnodyne_markedTriangleInnerHornInclusion _) hY)
    (isPullback_flatMapOverPrecomp Y (isPushout_H1 τ)) (Mp Y (e01₀ τ)) u α _
    (by rw [← h0, ← ha, Category.assoc]) _ hb.symm (toΓ Y τ u α) ?_ (pullback.lift_snd _ _ _)
  rw [toΓ, pullback.lift_fst, ha]

end Fibers


/-! ### Naturality in the diagram shape -/

section Naturality

variable (Y : MarkedSSetOver S) {L L' : SSet.{u}} (ι : L' ⟶ L)
  (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ S)

/-- The base `Δ² × L' ⟶ S` restricted along `ι : L' ⟶ L`. -/
abbrev rτ : (Δ[2] : SSet.{u}) ⊗ L' ⟶ S := ((Δ[2] : SSet.{u}) ◁ ι) ≫ τ

/-- Restriction of shapes along `ι`. -/
abbrev rs (D : MarkedSSet.{u}) (d : D.obj ⟶ Δ[2]) : sh (rτ ι τ) D d ⟶ sh τ D d :=
  shapeHom (D ◁ sharp.map ι) (by
    show (D ◁ sharp.map ι).hom ≫ (d ▷ L) ≫ τ = (d ▷ L') ≫ ((Δ[2] : SSet.{u}) ◁ ι) ≫ τ
    rw [whiskerLeft_hom]
    show (D.obj ◁ ι) ≫ (d ▷ L) ≫ τ = (d ▷ L') ≫ (_ ◁ ι) ≫ τ
    rw [← Category.assoc, whisker_exchange, Category.assoc])

theorem rs_shM {D D' : MarkedSSet.{u}} (m : D ⟶ D') {d : D.obj ⟶ Δ[2]}
    {d' : D'.obj ⟶ Δ[2]} (hm : m.hom ≫ d' = d) :
    rs ι τ D d ≫ shM τ m hm = shM (rτ ι τ) m hm ≫ rs ι τ D' d' := by
  apply Over.OverMorphism.ext
  exact whisker_exchange m (sharp.map ι)

@[reassoc]
theorem Mp_rs_shM {D D' : MarkedSSet.{u}} (m : D ⟶ D') {d : D.obj ⟶ Δ[2]}
    {d' : D'.obj ⟶ Δ[2]} (hm : m.hom ≫ d' = d) :
    Mp Y (rs ι τ D' d') ≫ Mp Y (shM (rτ ι τ) m hm) = Mp Y (shM τ m hm) ≫ Mp Y (rs ι τ D d) := by
  rw [← Mp_comp, ← Mp_comp, rs_shM]

variable (u : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u}))
  (α : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))

/-- The restricted vertex. -/
abbrev ru : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (Vx (rτ ι τ) 0) Y : SSet.{u}) :=
  u ≫ Mp Y (rs ι τ _ _)

/-- The restricted marked edge. -/
abbrev rα : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (E12 (rτ ι τ)) Y : SSet.{u}) :=
  α ≫ Mp Y (rs ι τ _ _)

/-- Restriction of `fibW` along `ι`. -/
def resW : fibW Y τ u α ⟶ fibW Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α) :=
  pullback.lift (pullback.fst _ _ ≫ Mp Y (rs ι τ _ _)) (pullback.snd _ _) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [Mp_rs_shM_assoc, Mp_rs_shM, fibW_condition₀_assoc]
    · simp only [Category.assoc, lift_snd]
      rw [Mp_rs_shM, fibW_condition₁_assoc])

/-- Restriction of `fibF` along `ι`. -/
def resF : fibF Y τ u α ⟶ fibF Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α) :=
  pullback.lift (pullback.fst _ _ ≫ Mp Y (rs ι τ _ _)) (pullback.snd _ _) (by
    have h := pullback.condition (f := lift (Mp Y (e02₀ τ)) (Mp Y (e02₂ τ)))
      (g := lift u (α ≫ Mp Y (e12₂ τ)))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [Mp_rs_shM]
      simpa using (h =≫ fst _ _) =≫ Mp Y (rs ι τ _ _)
    · simp only [Category.assoc, lift_snd, Mp_rs_shM]
      rw [show Mp Y (rs ι τ _ _) ≫ Mp Y (e12₂ (rτ ι τ)) = Mp Y (e12₂ τ) ≫ Mp Y (rs ι τ _ _) from
        Mp_rs_shM Y ι τ _ _]
      simpa using (h =≫ snd _ _) =≫ Mp Y (rs ι τ _ _))

/-- Restriction of `fibΓ` along `ι`. -/
def resΓ : fibΓ Y τ u α ⟶ fibΓ Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α) :=
  pullback.lift (pullback.fst _ _ ≫ Mp Y (rs ι τ _ _)) (pullback.snd _ _) (by
    have h := pullback.condition (f := lift (Mp Y (e01₀ τ)) (Mp Y (e01₁ τ)))
      (g := lift u (α ≫ Mp Y (e12₁ τ)))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [Mp_rs_shM]
      simpa using (h =≫ fst _ _) =≫ Mp Y (rs ι τ _ _)
    · simp only [Category.assoc, lift_snd, Mp_rs_shM]
      rw [show Mp Y (rs ι τ _ _) ≫ Mp Y (e12₁ (rτ ι τ)) = Mp Y (e12₁ τ) ≫ Mp Y (rs ι τ _ _) from
        Mp_rs_shM Y ι τ _ _]
      simpa using (h =≫ snd _ _) =≫ Mp Y (rs ι τ _ _))

theorem resW_toF : resW Y ι τ u α ≫ toF Y (rτ ι τ) _ _ = toF Y τ u α ≫ resF Y ι τ u α := by
  apply pullback.hom_ext
  · simp only [resW, resF, toF, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [Mp_rs_shM]
  · simp [resW, resF, toF]

theorem resW_toΓ : resW Y ι τ u α ≫ toΓ Y (rτ ι τ) _ _ = toΓ Y τ u α ≫ resΓ Y ι τ u α := by
  apply pullback.hom_ext
  · simp only [resW, resΓ, toΓ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [Mp_rs_shM]
  · simp [resW, resΓ, toΓ]

end Naturality

/-! ### Two out of three -/

open LeanFormalizations.Quasicategories in
/-- In a commutative square of Kan complexes whose two parallel sides are homotopy
equivalences, the other two sides are homotopy equivalences together. -/
theorem hasSimplicialHomotopyInverse_square_iff {A B C D : SSet.{u}} [A.KanComplex]
    [B.KanComplex] [C.KanComplex] [D.KanComplex] (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C)
    (b : B ⟶ D) (w : f ≫ b = a ≫ g) (ha : HasSimplicialHomotopyInverse a)
    (hb : HasSimplicialHomotopyInverse b) :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse g := by
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C' : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  let D' : KanHomotopyCategory.{u} := ⟨D, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := C') a) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ha
  have : IsIso (KanHomotopyCategory.classOf (X := B') (Y := D') b) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hb
  have hw := congrArg (KanHomotopyCategory.classOf (X := A') (Y := D')) w
  rw [KanHomotopyCategory.classOf_comp (Y := B'), KanHomotopyCategory.classOf_comp (Y := C')] at hw
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := B'),
    ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := C') (Y := D')]
  constructor
  · intro hf
    have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := C') a ≫
        KanHomotopyCategory.classOf (X := C') (Y := D') g) := by rw [← hw]; infer_instance
    exact IsIso.of_isIso_comp_left (KanHomotopyCategory.classOf (X := A') (Y := C') a) _
  · intro hg
    have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f ≫
        KanHomotopyCategory.classOf (X := B') (Y := D') b) := by rw [hw]; infer_instance
    exact IsIso.of_isIso_comp_right _ (KanHomotopyCategory.classOf (X := B') (Y := D') b)

open LeanFormalizations.Quasicategories in
theorem hasSimplicialHomotopyInverse_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : HasSimplicialHomotopyInverse f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms f hf

open SSet.modelCategoryQuillen in
theorem kanComplex_of_trivialKanFibrations {A B : SSet.{u}} [B.KanComplex] {f : A ⟶ B}
    (hf : trivialKanFibrations f) : A.KanComplex := by
  have := fibration_of_trivialKanFibrations hf
  exact HomotopicalAlgebra.isFibrant_of_fibration f

section Transfer

variable {Y : MarkedSSetOver S} (hY : markedAnodyne.rlp Y.hom) {L L' : SSet.{u}} (ι : L' ⟶ L)
  (τ : (Δ[2] : SSet.{u}) ⊗ L ⟶ S)
  (u : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (Vx τ 0) Y : SSet.{u}))
  (α : (Δ[0] : SSet.{u}) ⟶ (flatMapOver (E12 τ) Y : SSet.{u}))

open LeanFormalizations.Quasicategories in
include hY in
/-- **The transfer along a marked edge.** If restriction along `ι` is a homotopy equivalence on
the fibers `fibΓ` (maps from `u` to the source of `α`), then it is one on the fibers `fibF` (maps
from `u` to the target of `α`). -/
theorem hasSimplicialHomotopyInverse_resF [(fibΓ Y τ u α).KanComplex]
    [(fibΓ Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α)).KanComplex] [(fibF Y τ u α).KanComplex]
    [(fibF Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α)).KanComplex]
    (h : HasSimplicialHomotopyInverse (resΓ Y ι τ u α)) :
    HasSimplicialHomotopyInverse (resF Y ι τ u α) := by
  have hΓ := trivialKanFibrations_toΓ τ u α hY
  have hΓ' := trivialKanFibrations_toΓ (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α) hY
  have : (fibW Y τ u α).KanComplex := kanComplex_of_trivialKanFibrations hΓ
  have : (fibW Y (rτ ι τ) (ru Y ι τ u) (rα Y ι τ α)).KanComplex :=
    kanComplex_of_trivialKanFibrations hΓ'
  have hW := (hasSimplicialHomotopyInverse_square_iff _ _ _ _ (resW_toΓ Y ι τ u α)
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hΓ)
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hΓ')).2 h
  exact (hasSimplicialHomotopyInverse_square_iff _ _ _ _ (resW_toF Y ι τ u α)
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations (trivialKanFibrations_toF τ u α hY))
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations
      (trivialKanFibrations_toF (rτ ι τ) _ _ hY))).1 hW

end Transfer


/-! ### Fat fibers over a point and their image in the base -/

section FatFibers

variable {S X : SSet.{u}} (p : X ⟶ S) {L : SSet.{u}} (f : L ⟶ X) (x : (Δ[0] : SSet.{u}) ⟶ X)

/-- Postcomposition with `p` on strict fibers of fat undercategories,
`X^{f/} ×_X {x} ⟶ S^{f p/} ×_S {p x}`. -/
def fatFiberPost : fatUndercategoryFiber f x ⟶ fatUndercategoryFiber (f ≫ p) (x ≫ p) :=
  pullback.lift (pullback.fst _ _ ≫ fatUndercategoryChange (r := f ≫ p) f (𝟙 L) p (by simp))
    (pullback.snd _ _) (by
      rw [Category.assoc, fatUndercategoryChange_projection, ← Category.assoc, pullback.condition,
        Category.assoc])

@[reassoc (attr := simp)]
theorem fatFiberPost_fst : fatFiberPost p f x ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ fatUndercategoryChange (r := f ≫ p) f (𝟙 L) p (by simp) :=
  pullback.lift_fst _ _ _

/-- For a categorical fibration `p`, postcomposition on fat fibers over a point is a left
fibration: a base change of the map of HTT Proposition 4.2.1.6 with `K₀` empty. -/
theorem isLeftFibration_fatFiberPost (hp : SSet.categoricalFibrations p) :
    IsLeftFibration (fatFiberPost p f x) := by
  let k := (⊥ : L.Subcomplex).ι
  have : Mono k := inferInstanceAs (Mono (⊥ : L.Subcomplex).ι)
  let post := fatUndercategoryProjection (k ≫ f)
  have : IsIso post :=
    isIso_fatUndercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot (k ≫ f)
  let post' := fatUndercategoryProjection (k ≫ f ≫ p)
  have : IsIso post' :=
    isIso_fatUndercategoryProjection_of_isInitial SSet.Subcomplex.isInitialBot (k ≫ f ≫ p)
  have hpost : fatUndercategoryRelativeComparison k f p ≫ pullback.fst _ _ ≫ post =
      fatUndercategoryProjection f := by
    rw [← Category.assoc, fatUndercategoryRelativeComparison_fst]
    exact (fatUndercategoryChange_projection _ _ _ _).trans (Category.comp_id _)
  intro n i hi
  have hc := isLeftFibration_fatUndercategoryRelativeComparison k f p hp n i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let t : (Δ[n + 1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let x' : (Δ[0] : SSet.{u}) ⟶ fatUndercategory (k ≫ f) := x ≫ inv post
  have hb : (t ≫ x') ≫ fatUndercategoryChange (r := k ≫ f ≫ p) (k ≫ f) (𝟙 _) p (by simp) =
      (b ≫ pullback.fst _ _) ≫ fatUndercategoryChange (r := k ≫ f ≫ p) (f ≫ p) k (𝟙 _)
        (by simp) := by
    rw [← cancel_mono post', Category.assoc, Category.assoc, fatUndercategoryChange_projection,
      Category.assoc, Category.assoc, fatUndercategoryChange_projection, Category.comp_id,
      Category.assoc]
    rw [pullback.condition, ← Category.assoc b,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (b ≫ pullback.snd _ _) t]
    simp only [post, IsIso.inv_hom_id_assoc]
  let b' : (Δ[n + 1] : SSet.{u}) ⟶ relativeFatUndercategory k f p :=
    pullback.lift (t ≫ x') (b ≫ pullback.fst _ _) hb
  have sq' : CommSq (a ≫ pullback.fst _ _) (SSet.horn (n + 1) i).ι
      (fatUndercategoryRelativeComparison k f p) b' := by
    refine ⟨pullback.hom_ext ?_ ?_⟩
    · rw [← cancel_mono post]
      simp only [Category.assoc, b', pullback.lift_fst, x', IsIso.inv_hom_id, Category.comp_id]
      rw [hpost, pullback.condition, ← Category.assoc, ← Category.assoc]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, b', pullback.lift_snd, fatUndercategoryRelativeComparison_snd]
      rw [← sq.w_assoc, fatFiberPost_fst]
  let l := sq'.lift
  have hl : l ≫ fatUndercategoryProjection f = t ≫ x := by
    rw [← hpost, ← Category.assoc, sq'.fac_right]
    simp only [b', pullback.lift_fst_assoc, x', Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  refine ⟨⟨⟨pullback.lift l t hl, ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact sq'.fac_left
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, fatFiberPost_fst, pullback.lift_fst_assoc,
        ← fatUndercategoryRelativeComparison_snd, ← Category.assoc, sq'.fac_right]
      simp [b']
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end FatFibers

end CartesianConeTransport

end

end HigherToposTheory
