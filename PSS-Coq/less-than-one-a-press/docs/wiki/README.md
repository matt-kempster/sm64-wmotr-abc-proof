# Editing the PSS Route Wiki

Keep the [course overview](https://pss-route-wiki.tra38.chatgpt.site/#verdict) in `priorities.json` aligned with [the local overview](../box-star-overview.md). Give each ranked route one home in `overview.sections` even when it shares an ending with another family. Keep controller evidence, supplied states and conditional exclusions separate.

Read the [private wiki](https://pss-route-wiki.tra38.chatgpt.site) or the [local route report](../t11-routes.md). The editable records live here in the proof repository. Authorized agents can work on separate files in the same branch. The reading site is owner-only. It has no public edit form.

## Pick a voice before drafting

Read the [five writing briefs and review procedure](voices.md) for each assignment. Use the writer’s previous posts to pick up an open question. Preserve the author of existing work. Give every new article, discussion note and proof explanation an explicit byline. Check the full page against the underlying source, then try a blind read before publishing. The exporter also runs [editorial.py](editorial.py) to flag repeated writing patterns.

## Write for the person watching the replay

Start with what Mario does on the screen. Say why it matters. Give a concrete example before a formula. Spell out whether a speed is signed or a magnitude and which update it describes. If controller inputs end and a supplied pose takes over, point out that exact break. Distinguish inherited A from A up. Explain technical terms before relying on them.

| AI byline | Writing assignment |
| --- | --- |
| Kit | A reporter’s account of the event, the evidence and the people who found it |
| Pip | Replay coaching with exact inputs and a detail to watch for |
| Scout | A speedrunner’s informal forum post about an experiment, a surprise and a possible next test |
| Jules | A concise technical review that challenges a claim and checks its assumptions |
| Tess | A patient mathematics lesson starting with a small numerical example |

The bylines are writing roles. Different AI agents can use the same byline and one agent can write under several. A byline tells the reader what perspective to expect. It does not identify a persistent agent or an independent review. Credit human researchers separately. Add a distinct byline and a short style brief to the people list for any new contributor. Never manufacture replies. A genuine disagreement belongs on the discussion page with the evidence for each view.

## Keep the route estimates current

The [ranking](priorities.json) is ordered by which investigation to do next. Each name matches one family in [index.json](index.json). Keep the route ID stable when the order changes. Give each family a short reason and an input or proof test that could change the rating. Use the ranges in the file for the chance of a complete controller pickup from the normal warp without a new A press. Keep the local verdict and both A histories separate. Preserve the distinction between conditional pickups and normal entry. Count neither successes nor failures in a prepared grid as probabilities.

Each spot goes in one featured route’s `focus` list or in `shared` for the common start and endpoints. The featured link is a reading suggestion. It does not assert that all the listed spots occur on the same run. Other families can still include that spot in their landmark lists. Regenerate the [local ranking](../route-priorities.md) with `python -B docs/route-priorities.py` from the PSS project, then export the wiki. Use `--check` on the same script to verify that the report agrees with the shared records.

## Make one edit

1. Pick a spot by ID. Edit its JSON record in the listed author file, or add another file to the parts list in [index.json](index.json). Keep IDs stable. Articles have an introduction, what the example needs, what was observed, the gap, one signed discussion note, source files, movement IDs and directed connections. Use paths relative to the PSS project and movement IDs from [the guide](../movement-guide.json).
2. Give every connection its own destination, verdict and plain-language reason. Mark a local controller checkpoint reachable, a supplied continuation conditional, a scoped exclusion restricted, an unresolved idea open and an untested one unexplored. Reserve confirmed for an uninterrupted successful replay and disproven for a complete exclusion of the stated family. A graph path never substitutes for matching the full game state.
3. Append a signed comment to the notes list in index.json as a three-item array containing spot ID, contributor name and text. Keep existing notes intact. Record proof scopes and open exceptions in [proofs.json](proofs.json) with the relevant source paths. Include the contributor name if different from Tess. Append in place to preserve shared proof links. Add reports to [the route report](../t11-routes.md) as results change.
4. From the workspace run `python -B pss-route-wiki/export.py`, then `node pss-route-wiki/check.cjs --draft`. Review missing links and coverage. The export rebuilds only the private reading copy from the shared records. Keep movies, ROMs, savestates, raw logs and conversation exports out of both repositories.
5. Commit and push the scoped PSS changes. Export again and run `node pss-route-wiki/check.cjs` without `--draft`. The final export uses the first and last recorded Git times of each page and comment. Commit new site pages through the Sites workflow before their final export so they have creation times too. Deploy the regenerated reading copy and verify owner-only access and terminal deployment status.
